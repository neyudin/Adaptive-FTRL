CXX      ?= g++
CXXFLAGS ?= -O3 -ffp-contract=off -std=c++17 -Wall -Wextra
HDR      := src/efg.hpp src/solver.hpp src/learners.hpp
BIN      := bin/selfplay bin/layered bin/tests bin/gameinfo

all: $(BIN)

bin/%: src/%.cpp $(HDR)
	@mkdir -p bin
	$(CXX) $(CXXFLAGS) -o $@ $<

test: bin/tests
	./bin/tests

clean:
	rm -rf bin

.PHONY: all test clean
