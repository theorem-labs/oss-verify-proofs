(* This file states or restates instruction words of the task's compiled program (third-party object code: the upstream library at its pinned commit, the C library, the sanitizer runtime and the task authors' wrapper) for use in the proofs - see NOTICE. No Anthropic licence header is applied to this file. *)
(* Modified by Theorem Labs, 2026-10: new file, written by a Theorem Labs lane, the B2 walk prover, for
   another Theorem Labs lane: the CODE WALK of knock's FIRST StackDepotPut (StackDepotPut 0x70ef0, which tail-jumps to
   StackDepotBase<StackDepotNode,1,20>::Put 0x70f10; fuzz_knock.asan sha256 61768cf4739b...) around its two first-use
   callees, as segment lemmas in continuation-passing form. lib/A/AD3j.v (the statement tfib_depot_first_put_spec)
   composes K1-K3 with S7 (lib/A/AD3g.v tfib_tlm_create_nb_ok, TwoLevelMap::Create 0x71714) and S1 (lib/A/AD3a.v
   tfib_store_ok, StackStore::Store 0x6e8f4):
     K1 put_to_create        0x70ef0 -> 0x71714 (Create's entry; ra 0x71190)
     K2 create_ret_to_store  0x71190 -> 0x6e8f4 (Store's entry, inside StackDepotNode::store 0x70c08; ra 0x70c34)
     K3 store_ret_to_exit    0x70c34 -> Put's return to its caller
   and K0 put_size0 is the size-0 early return (0x70ef0 -> Put's return, a0 = 0).
   Each lemma: for any postcondition Q, if Q's run holds from every state that meets the boundary facts at the end PC,
   it holds from the start PC. The boundary facts of K1-K3 are the named Definitions at_create_call, at_store_call,
   put_exit. K1 reads the hash constants at 0x102d8 / 0x102f8 / 0x10388 through as_const (AD3j's premise).

   THE CODE (A image; DP = as_depot B = 0x180418, SS = as_store B = 0x170408; disassembly of the packed base's
   segment hex file *_seg_001.hex, (internal path))
     0x70ef0 StackDepotPut: a2 := a1 (n); a1 := DP; a3 := a0 (buf); a0 := DP; a1 := buf; a3 := 0; j Put.
     0x70f10 Put: frame 0x70 at P = sp - 112: ra, s0-s9 at P + 0x68 .. P + 0x18; s0 := 0; s1 := DP; buf at P + 8, n at
       P + 16; n = 0 or buf = 0 -> return 0 (not taken: tr <> []).
     0x70f68-0x71000 the hash loop over the n trace words (constants DH_M / DH_M8 / DH_SEED from 0x102d8 / 0x102f8 /
       0x10388): s3 := h = tfib_dhash tr; s6 := 0xffff; s7 := 0x7fffffff.
     0x71004 s2 := DP + 4 * (h mod 2^20); lw tab[b1] = 0; s8 := DP + 0x400010 (map1_); s9 := 0; s4 := DP + 0x400008
       (mu_ = DP + tlm_mu); beqz -> 0x71088.
     0x7108c jal lock 0x71684 (frame 48 at P - 48): lr.w / sc.w tab[b1] := 0x80000000; returns the old word 0.
     0x71090 s5 := 0; beq 0, s9 -> 0x710c0: amoadd.w n_uniq_ids (DP + d_nuniq) 0 -> 1; s1 := 1; s7 := 1; a1 := 1 >> 16 = 0;
       ld map1_[0] = 0 -> 0x71188: a0 := s4; jal Create 0x71714 (ra 0x71190).                                   [K1]
     0x71190 j 0x710f8: s1 := x + 16 (x = Create's result, node 1); a2 := P + 8; a0 := s1; a1 := 0; a3 := h;
       jal StackDepotNode::store 0x70c08 (ra 0x71118): frame 32 at N = P - 32 (ra at N + 0x18, s0 at N + 0x10);
       s0 := x + 16; node.hash := h (sd at x + 16); pack := 0 at N + 8; a0 := SS; a1 := P + 8; a2 := N + 8;
       jal Store 0x6e8f4 (ra 0x70c34).                                                                        [K2]
     0x70c34 ld pack (0); node.store_id := a0 (sw at x + 28); pack = 0 -> restore ra, s0; ret to 0x71118:
       node.link := s5 = 0 (sw at x + 24); fence; a0 := 1; tab[b1] := 1 (the unlock); s0 = 0 -> restore ra, s0-s9;
       ret (a0 = 1).                                                                                           [K3]
   Stack below Put's entry sp: Put 112, the lock 48 more (160); the callees' bands are S7's and S1's.

   The walk uses the symbolic runner of AFem.v (the mapped-case Put) with first-use seeds: AFem's Section s lemmas
   assume layout_ok and AFek's sstates carry DF_fixed (NB, SB >= 4096, n_uniq_ids >= 1), false at the first Put, so
   the seeds, the loop state and the frame invariant are rebuilt here; AFem's hash_loop is ported. *)
(* Modified by Theorem Labs, 2026-12: made from lib/A/AD3k.v: its 2026-10 Modified by line is here, with the listing of StackDepotPut's and Put's code (THE CODE) that lib/A/AD3k.v no longer holds; in that listing, an internal name in the file name of the packed base's segment hex file is replaced by words that say what that file is; this file holds only comments. *)
