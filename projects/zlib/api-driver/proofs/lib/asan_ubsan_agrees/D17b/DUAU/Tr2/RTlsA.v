(*                       , D17b/DUAU/Tr2/RTlsA.v EDITION 2 (   ; the     's rulings        /       , lockstep with
             's DUA edition): the AU RELABEL of           's                                  (D17b/DUA/RTlsA, the
   plain-twin form accepted by the        team            ) by                      AddrA -> AddrAU, D17b.DUA -> D17b.DUAU
   (DAImg -> DAUImg); no other byte of the body differs. WHY: edition 1's rauxv_okA (ten fixed pairs, key 3 first, 160
   bytes) is FALSE at main's entry on the lps          block (27 or 29 entries, key 33 first), and rauxv_okA is a
   conjunct of ArmStmtA.MemInvA, so MemInvA could never be established at the start-up top. rauxv_okA keeps its NAME
   and ARITY (m B); rauxv_listA's arguments change to (vs r rnd); NEW rauxv_listA_length. RATP_A / RERRNO_A unchanged.
   SUPERSEDES edition 1,                                   Placed only in the combined DUA + DUAU base round. *)
(*           (ASan statement layer, arms,           ; r2 10-31, note sitegaps-0403 G4: the auxv vector and the random
   bytes lie below 2^47, where the allocator's client view reaches, as the initial stack does): the thread-pointer, errno and auxv facts of the arm statements on
   the dsl ASan image: the twins of DU/RMallocRep.RATP / RERRNO and DU/RMallocTree.rauxv_ok (musl's TLS layout and
   __libc.auxv are the same code in both builds; only the addresses move: tp = builtin_tls + 200, as AddrA's TLS rows
   were vouched for, and errno at tp - 164). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg.
Import ListNotations.
Open Scope Z_scope.

Definition RATP_A : Z := (addr! (AddrAU.d_builtin_tls + 0xc8)).          (* tp *)
Definition RERRNO_A : Z := (addr! (AddrAU.d_builtin_tls + 0x24)).        (* tp - 164 *)

(*                       (G1a, PROPOSAL): the lps          auxv. StackLayout.auxv_entries writes ARCH_DLINFO's ten
   entries first, then create_elf_tables' sixteen, then the CONFIG_RSEQ pair when [r], then AT_NULL: 27 or 29
   entries. Every value word is free except AT_RANDOM's, which __libc's AT_RANDOM walk reads. This is the twin of
        's D17b/DU/RMallocTree.rauxv_list / rauxv_ok, at the ASan bound 2^47. The 11-15 form (ten entries, 160
   bytes, key 3 first) is false at main's entry on the new block, whose first key is 33. *)
Definition rauxv_listA (vs : list Z) (r : bool) (rnd : Z) : list word :=
  map (Z_to_bv 64) ([33; nth 0 vs 0; 40; nth 1 vs 0; 41; nth 2 vs 0; 42; nth 3 vs 0; 43; nth 4 vs 0;
                     44; nth 5 vs 0; 45; nth 6 vs 0; 46; nth 7 vs 0; 47; nth 8 vs 0; 51; nth 9 vs 0;
                     16; nth 10 vs 0; 6; nth 11 vs 0; 17; nth 12 vs 0; 3; nth 13 vs 0; 4; nth 14 vs 0;
                     5; nth 15 vs 0; 7; nth 16 vs 0; 8; nth 17 vs 0; 9; nth 18 vs 0; 11; nth 19 vs 0;
                     12; nth 20 vs 0; 13; nth 21 vs 0; 14; nth 22 vs 0; 23; nth 23 vs 0; 25; rnd;
                     31; nth 24 vs 0]
                    ++ (if r then [27; 28; 28; 32] else []) ++ [0; 0]).

Lemma rauxv_listA_length : forall vs r rnd,
  length (rauxv_listA vs r rnd) = (if r then 58 else 54)%nat.
Proof. intros vs [|] rnd; reflexivity. Qed.

Section RA. Context {rc : runConstT}.
Definition rauxv_okA (m : word -> option byte) (B : Z) : Prop :=
  exists av (vs : list Z) (r : bool) rnd,
    rw_cells psegs m RAUXV_CELL [C8 (Z_to_bv 64 av)]
    /\ bytes_at psegs m av (u64s (rauxv_listA vs r rnd))
    /\ bytes_at psegs m (rnd + 8) (le8 (Z_to_bv 64 SECRET))
    /\ ATOP <= B /\ B <= av /\ av + 8 * Z.of_nat (length (rauxv_listA vs r rnd)) <= 2^47
    /\ B <= rnd + 8 /\ rnd + 16 <= 2^47 /\ 0 <= rnd < 2^64.
End RA.
