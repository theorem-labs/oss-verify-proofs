(*                      (                      ;                   /       ;     , ICOPY's import chain): r2 edition
   D17b/DUA/Tr2/Zi/A_icF2 =           's e12x base (          the 11-15         D17b/DUA/Zi/A_icF2.v through relabel_a1 +
   repath_a1) and                                             (     speed, proof text only): aicA_mc2_ok's six goals from
   + 0x330 on are the Section lemmas aicA_mc2_t1 .. t6 (statements = the goals' contexts as `Show` printed them, image
   numerals by AddrA names and addr!); walk chains one step per sentence; a store's zstep runs with the disjunctive
   placement facts it does not need hidden (boxF / hideF; each store's lia transports case-split every disjunction).
   NO STATEMENT CHANGED (aicA_mc2_ok : aicA_mc2 as 11-15). The 11-15 header follows. *)
(*        (                ),            (G2, the ASan ORIGINAL image;             's board entry of         "the
   original inflateCopy's ASan walk"):
   Orig/DUA/Zi/A_icF2.v: THE WALK OF Orig/DUA/Zi/A_icStmt.aicA_mc2: zlib 1.4's inflateCopy AS THE ORIGINAL IMAGE COMPILES
   IT (no patch 02), back from memcpy(copy, state, 7176) (inflateCopy + 0x28c;                         
   l.123045-      , my listing copy                                              ): the copy's strm, lencode AND
   distcode UNDER THE ONE TEST OF lencode, next, then the window's memcpy or the last two stores and the return.
   WRITTEN AFTER pc-inflate's patched DUA/Zi/A_icF2.v (            's 1.4 edition): the same statement shape, the same
   kit (A_rkKitA's sh_atx / sh_rd, the footprint stepper), the same order of the cells. WHAT DIFFERS FROM THE PATCHED
   WALK, ALL OF IT:
   (1) THE REGISTERS: copy in s0, the source's state S in s1, dest in s7 (the patched image reloads it from the
       frame's slot 0(sp); the original never reads the slot), SHB in s6, the new window W' in s4, the shadow address
       of S + 88 in s10; the pointer arithmetic in a1 .. a5.
   (2) NO PATCH 02: ONE TEST DECIDES BOTH POINTERS. `bltu a2,a3` (+ 0x2c4: lencode < S + 1384) and `bltu a1,a2`
       (+ 0x2d4: S + 7156 < lencode) both jump to + 0x330, PAST BOTH STORES; the fall-through (+ 0x2d8 .. + 0x32c)
       stores copy->lencode := C + 1384 + (lencode - (S + 1384)) AND copy->distcode := (C + 1384 - (S + 1384)) +
       distcode, with NO test of distcode. So the walk has three paths to + 0x330 (the patched: nine), and the
       second cell is A_icStmt's [rebase_dcA S C lc dc]. Nothing here says when that equals the model's copy: that
       is the both-or-neither fact, which is the model's to carry (A_icF's rebase_dcA_same is the bridge).
   (3) THE RESULT CODE on the no-window path is the shadow byte of copy + 88 just read as zero (`mv a0,a2` at
       + 0x214), as in A_icF's aicA_mc3_ok.
   No unfinished proof, no added assumption (r2: reworded for the grep gate). Addresses through AddrA only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.   (*            addr! in the r2 tail lemmas *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a RtCellsA Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require Import ShadowKitA A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require Import A_updwinF A_iendF A_iinitF A_rkKitA A_icStmt A_icF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the shared epilogue from inflateCopy + 0x214: mv a0,a2 ; the 13 restores ; add sp,sp,112 ; ret *)
Local Ltac ic_ret FR ST sp := do 15 zstep; release_frame FR ST sp; zstep; apply evtF_done.

(* r2 (         ,     ): an opaque box that hides a disjunctive placement fact from the lias of zstep's store
   transport (each such lia case-splits every disjunction in context; a store into C needs CM / CPD / SC, a store into
   pd needs PDM / PDA / SPD / CPD): hideF before the store, unfold boxF after *)
Definition boxF (P : Prop) : Prop := P.
Ltac hideF H := let T := type of H in change (boxF T) in H.

Section Walk2.
Context {rc : runConstT}.

  (* r2 (         ,     ): goal 1 of aicA_mc2_ok at + 0x330 (no window): its context as `Show 1` printed it
     (                     ), image numerals by their AddrA names; the proof is the 11-15 tail, one goal *)
  Lemma aicA_mc2_t1 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' whave lc dc nx : Z),
    forall (Q : machine_state → Prop),
    forall (m : word → option byte),
    forall (j0 j00 j88 j160 j56 : list byte),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 : word),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp - 112 - 4096),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : 0 <= pd ∧ pd + 112 <= 2147450880 ∨ 17594333495296 <= pd ∧ pd + 112 <= 2 ^ 47),
    forall (PDA : pd + 112 <= lo ∨ sp <= pd),
    forall (PDI : AddrA.img_hi <= pd),
    forall (LI : AddrA.img_hi <= lo),
    forall (RIMG : rng RNG 65536 (AddrA.img_hi - 65536)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPD : rng RNG pd 112),
    forall (SVD : Z),
    forall (RPDS : rng RNG SVD 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S ∧ S + 7176 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 7176 <= 2 ^ 47),
    forall (SI : AddrA.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPD : pd + 112 <= S ∨ S + 7176 <= pd),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : 0 <= C ∧ C + 7176 <= 2147450880 ∨ 17594333495296 <= C ∧ C + 7176 <= 2 ^ 47),
    forall (CI : AddrA.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPD : pd + 112 <= C ∨ C + 7176 <= pd),
    forall (RC : rng RNG C 7176),
    forall (SVC : Z),
    forall (RCS : rng RNG SVC 897),
    forall (SC : S + 7176 <= C ∨ C + 7176 <= S),
    forall (m0 : word → option byte),
    forall (ST : stk psegs m0 lo (sp - 112)),
    forall (MI : mem_inv psegs m0),
    forall (FR : rw_cells psegs m0 (sp - 112) [CB 8 j0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (LD : rw_cells psegs m0 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]),
    forall (NX : rw_cells psegs m0 (S + 160) [C8 (Z_to_bv 64 nx)]),
    forall (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (C88 : rw_cells psegs m0 (C + 88) [CB 8 j88]),
    forall (CLD : rw_cells psegs m0 (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))]),
    forall (C160 : rw_cells psegs m0 (C + 160) [CB 8 j160]),
    forall (SZC : u8ro psegs m0 SVC (repeat (Z_to_bv 8 0) 897)),
    forall (D56 : rw_cells psegs m0 (pd + 56) [CB 8 j56]),
    forall (SZD : u8ro psegs m0 SVD (repeat (Z_to_bv 8 0) 14)),
    forall (LCR : 0 <= lc < 2 ^ 64),
    forall (DCR : 0 <= dc < 2 ^ 64),
    forall (NXR : S + 1384 <= nx <= S + 1384 + 5776),
    forall (WPR : 0 <= W' < 2 ^ 64),
    forall (K0 : W' = 0 → ∀ m' : word → option byte, munch ([(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo sp → rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] → rw_cells psegs m' (C + 88) [C8 (Z_to_bv 64 0)] → rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))] → rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] → rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 C)] → ∀ y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word, Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (KW : W' ≠ 0 → ∀ (m' : word → option byte) (a3 a4 a5 : word), munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo (sp - 112) → rw_cells psegs m' (sp - 112) [CB 8 j0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] → rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] → rw_cells psegs m' (C + 88) [CB 8 j88] → rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))] → rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] → rw_cells psegs m' (pd + 56) [CB 8 j56] → shz0 psegs m' S 7176 → shz0 psegs m' C 7176 → shz0 psegs m' pd 112 → evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (AddrA.f_inflateCopy + 920)) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 C) (Z_to_bv 64 S) (Z_to_bv 64 W') (Z_to_bv 64 W) (Z_to_bv 64 whave) a3 a4 a5 y16 y17 y18 y19 (Z_to_bv 64 W') y21 (Z_to_bv 64 SHB) (Z_to_bv 64 pd) y24 y25 (Z_to_bv 64 (shadow_of (S + 88))) y27 y28 y29 y30 y31) F (Z_to_bv 64 AddrA.f___asan_memcpy) fc None m' (seg_rom psegs))),
    forall (LO0 : 0 <= lo),
    forall (SR : 0 < S ∧ S + 7176 <= 2 ^ 47),
    forall (CRR : 0 < C ∧ C + 7176 <= 2 ^ 47),
    forall (PDR : 0 < pd ∧ pd + 112 <= 2 ^ 47),
    forall (SVSB : 2147450880 <= SVS ∧ SVS + 897 <= 17594333495296),
    forall (SVCB : 2147450880 <= SVC ∧ SVC + 897 <= 17594333495296),
    forall (SVDB : 2147450880 <= SVD ∧ SVD + 14 <= 17594333495296),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (ESVC : id (SVC = C ≫ 3 + 2147450880)),
    forall (ESVD : id (SVD = pd ≫ 3 + 2147450880)),
    forall (W0 : W' = 0),
    forall (MU : munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168); (C + 88, C + 96); (pd + 56, pd + 64)] m m0),
    forall (WM : wmono psegs m m0),
    forall (RD : ov_read_bytes psegs m (wa (SVC + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (C0 : rw_cells psegs m0 C [C8 (Z_to_bv 64 pd)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 15)) 1 = Some [Z_to_bv 8 0]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some y15) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 pd)) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some y19) TEmpty) (Some (Z_to_bv 64 (S + 120))) (TNode TEmpty (Some y27) TEmpty))) (Some y1) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some y25) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some y21) TEmpty) (Some (Z_to_bv 64 (S + 1384))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some y16) TEmpty) (Some (Z_to_bv 64 C)) (TNode TEmpty (Some y24) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 W')) TEmpty) (Some (Z_to_bv 64 lc)) (TNode TEmpty (Some y28) TEmpty))) (Some (Z_to_bv 64 (sp - 112))) (TNode (TNode (TNode TEmpty (Some y18) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some (Z_to_bv 64 (SVS + 11))) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 (C + 1384))) (TNode TEmpty (Some y30) TEmpty))))) F (Z_to_bv 64 (addr! (AddrA.f_inflateCopy + 0x330))) fc None m0 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j00 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 MU WM RD C0 RD0.
    (* next (+ 0x330): add a1,s1,160 ; srl a2 ; add a2 ; lbu shadow(S + 160) ; bnez ; add a2,s0,160 ; srl a5 ; add a5 ;
       lbu shadow(C + 160) ; bnez ; ld a1 = next ; sub a4,a4,a3 ; add a1,a4,a1 ; sd -> copy->next *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 160) 20. sh_rd SZS 20. zstep. zstep. if_false.
    zstep. zstep. zstep. sh_atx ESVC SVC C (C + 160) 20. sh_rd SZC 20. zstep. zstep. if_false.
    zstep. zstep. zstep. hideF PDM. hideF PDA. hideF SPD. hideF SM. zstep. unfold boxF in PDM, PDA, SPD, SM.
    replace (C + 1384 - (S + 1384) + nx) with (C + (nx - S)) in C160 by lia.
    (* beqz s4 *)
    zstep.
    brF_t KW0. clear KW0. lazymatch type of W0 with ?w = 0 => subst w end.
    (* no window (+ 0x39c): add a1,s0,88 ; srl a2 ; add a2 ; lbu a2 = shadow(C + 88) ; bnez ;
       sd s4 -> copy->window ; j + 0x1f4: add a0,a0,56 ; srl a1 ; add a1 ; lbu shadow(pd + 56) ; bnez ;
       sd s0 -> dest->state ; j + 0x214 ; the epilogue (a0 := a2 = 0) *)
    zstep. zstep. zstep. sh_atx ESVC SVC C (C + 88) 11. sh_rd SZC 11. zstep. zstep. if_false. hideF PDM. hideF PDA. hideF SPD. hideF SM. zstep. unfold boxF in PDM, PDA, SPD, SM. zstep.
    zstep. zstep. zstep. sh_atx ESVD SVD pd (pd + 56) 7. sh_rd SZD 7. zstep. zstep. if_false. hideF SM. hideF CM. hideF SC. zstep. unfold boxF in SM, CM, SC. zstep.
    ic_ret FR ST sp. replace (sp - 112 + 112) with sp by lia.
    eapply K0; [reflexivity | exact MU | exact WM | exact MI | exact ST | exact C0 | exact C88 | exact CLD
               | exact C160 | exact D56].
  Qed.

  (* r2 (         ,     ): goal 2 of aicA_mc2_ok at + 0x330 (no window): its context as `Show 2` printed it
     (                     ), image numerals by their AddrA names; the proof is the 11-15 tail, one goal *)
  Lemma aicA_mc2_t2 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' whave lc dc nx : Z),
    forall (Q : machine_state → Prop),
    forall (m : word → option byte),
    forall (j0 j00 j88 j160 j56 : list byte),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 : word),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp - 112 - 4096),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : 0 <= pd ∧ pd + 112 <= 2147450880 ∨ 17594333495296 <= pd ∧ pd + 112 <= 2 ^ 47),
    forall (PDA : pd + 112 <= lo ∨ sp <= pd),
    forall (PDI : AddrA.img_hi <= pd),
    forall (LI : AddrA.img_hi <= lo),
    forall (RIMG : rng RNG 65536 (AddrA.img_hi - 65536)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPD : rng RNG pd 112),
    forall (SVD : Z),
    forall (RPDS : rng RNG SVD 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S ∧ S + 7176 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 7176 <= 2 ^ 47),
    forall (SI : AddrA.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPD : pd + 112 <= S ∨ S + 7176 <= pd),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : 0 <= C ∧ C + 7176 <= 2147450880 ∨ 17594333495296 <= C ∧ C + 7176 <= 2 ^ 47),
    forall (CI : AddrA.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPD : pd + 112 <= C ∨ C + 7176 <= pd),
    forall (RC : rng RNG C 7176),
    forall (SVC : Z),
    forall (RCS : rng RNG SVC 897),
    forall (SC : S + 7176 <= C ∨ C + 7176 <= S),
    forall (m0 : word → option byte),
    forall (ST : stk psegs m0 lo (sp - 112)),
    forall (MI : mem_inv psegs m0),
    forall (FR : rw_cells psegs m0 (sp - 112) [CB 8 j0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (LD : rw_cells psegs m0 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]),
    forall (NX : rw_cells psegs m0 (S + 160) [C8 (Z_to_bv 64 nx)]),
    forall (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (C88 : rw_cells psegs m0 (C + 88) [CB 8 j88]),
    forall (CLD : rw_cells psegs m0 (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))]),
    forall (C160 : rw_cells psegs m0 (C + 160) [CB 8 j160]),
    forall (SZC : u8ro psegs m0 SVC (repeat (Z_to_bv 8 0) 897)),
    forall (D56 : rw_cells psegs m0 (pd + 56) [CB 8 j56]),
    forall (SZD : u8ro psegs m0 SVD (repeat (Z_to_bv 8 0) 14)),
    forall (LCR : 0 <= lc < 2 ^ 64),
    forall (DCR : 0 <= dc < 2 ^ 64),
    forall (NXR : S + 1384 <= nx <= S + 1384 + 5776),
    forall (WPR : 0 <= W' < 2 ^ 64),
    forall (K0 : W' = 0 → ∀ m' : word → option byte, munch ([(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo sp → rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] → rw_cells psegs m' (C + 88) [C8 (Z_to_bv 64 0)] → rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))] → rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] → rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 C)] → ∀ y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word, Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (KW : W' ≠ 0 → ∀ (m' : word → option byte) (a3 a4 a5 : word), munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo (sp - 112) → rw_cells psegs m' (sp - 112) [CB 8 j0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] → rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] → rw_cells psegs m' (C + 88) [CB 8 j88] → rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))] → rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] → rw_cells psegs m' (pd + 56) [CB 8 j56] → shz0 psegs m' S 7176 → shz0 psegs m' C 7176 → shz0 psegs m' pd 112 → evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (AddrA.f_inflateCopy + 920)) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 C) (Z_to_bv 64 S) (Z_to_bv 64 W') (Z_to_bv 64 W) (Z_to_bv 64 whave) a3 a4 a5 y16 y17 y18 y19 (Z_to_bv 64 W') y21 (Z_to_bv 64 SHB) (Z_to_bv 64 pd) y24 y25 (Z_to_bv 64 (shadow_of (S + 88))) y27 y28 y29 y30 y31) F (Z_to_bv 64 AddrA.f___asan_memcpy) fc None m' (seg_rom psegs))),
    forall (LO0 : 0 <= lo),
    forall (SR : 0 < S ∧ S + 7176 <= 2 ^ 47),
    forall (CRR : 0 < C ∧ C + 7176 <= 2 ^ 47),
    forall (PDR : 0 < pd ∧ pd + 112 <= 2 ^ 47),
    forall (SVSB : 2147450880 <= SVS ∧ SVS + 897 <= 17594333495296),
    forall (SVCB : 2147450880 <= SVC ∧ SVC + 897 <= 17594333495296),
    forall (SVDB : 2147450880 <= SVD ∧ SVD + 14 <= 17594333495296),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (ESVC : id (SVC = C ≫ 3 + 2147450880)),
    forall (ESVD : id (SVD = pd ≫ 3 + 2147450880)),
    forall (W0 : W' = 0),
    forall (MU : munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168); (C + 88, C + 96); (pd + 56, pd + 64)] m m0),
    forall (WM : wmono psegs m m0),
    forall (RD : ov_read_bytes psegs m (wa (SVC + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (C0 : rw_cells psegs m0 C [C8 (Z_to_bv 64 pd)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 15)) 1 = Some [Z_to_bv 8 0]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some y15) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 pd)) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some y19) TEmpty) (Some (Z_to_bv 64 (S + 7156))) (TNode TEmpty (Some y27) TEmpty))) (Some y1) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some y25) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some y21) TEmpty) (Some (Z_to_bv 64 (S + 1384))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some y16) TEmpty) (Some (Z_to_bv 64 C)) (TNode TEmpty (Some y24) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 W')) TEmpty) (Some (Z_to_bv 64 lc)) (TNode TEmpty (Some y28) TEmpty))) (Some (Z_to_bv 64 (sp - 112))) (TNode (TNode (TNode TEmpty (Some y18) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some (Z_to_bv 64 (SVS + 11))) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 (C + 1384))) (TNode TEmpty (Some y30) TEmpty))))) F (Z_to_bv 64 (addr! (AddrA.f_inflateCopy + 0x330))) fc None m0 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j00 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 MU WM RD C0 RD0.
    (* next (+ 0x330): add a1,s1,160 ; srl a2 ; add a2 ; lbu shadow(S + 160) ; bnez ; add a2,s0,160 ; srl a5 ; add a5 ;
       lbu shadow(C + 160) ; bnez ; ld a1 = next ; sub a4,a4,a3 ; add a1,a4,a1 ; sd -> copy->next *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 160) 20. sh_rd SZS 20. zstep. zstep. if_false.
    zstep. zstep. zstep. sh_atx ESVC SVC C (C + 160) 20. sh_rd SZC 20. zstep. zstep. if_false.
    zstep. zstep. zstep. hideF PDM. hideF PDA. hideF SPD. hideF SM. zstep. unfold boxF in PDM, PDA, SPD, SM.
    replace (C + 1384 - (S + 1384) + nx) with (C + (nx - S)) in C160 by lia.
    (* beqz s4 *)
    zstep.
    brF_t KW0. clear KW0. lazymatch type of W0 with ?w = 0 => subst w end.
    (* no window (+ 0x39c): add a1,s0,88 ; srl a2 ; add a2 ; lbu a2 = shadow(C + 88) ; bnez ;
       sd s4 -> copy->window ; j + 0x1f4: add a0,a0,56 ; srl a1 ; add a1 ; lbu shadow(pd + 56) ; bnez ;
       sd s0 -> dest->state ; j + 0x214 ; the epilogue (a0 := a2 = 0) *)
    zstep. zstep. zstep. sh_atx ESVC SVC C (C + 88) 11. sh_rd SZC 11. zstep. zstep. if_false. hideF PDM. hideF PDA. hideF SPD. hideF SM. zstep. unfold boxF in PDM, PDA, SPD, SM. zstep.
    zstep. zstep. zstep. sh_atx ESVD SVD pd (pd + 56) 7. sh_rd SZD 7. zstep. zstep. if_false. hideF SM. hideF CM. hideF SC. zstep. unfold boxF in SM, CM, SC. zstep.
    ic_ret FR ST sp. replace (sp - 112 + 112) with sp by lia.
    eapply K0; [reflexivity | exact MU | exact WM | exact MI | exact ST | exact C0 | exact C88 | exact CLD
               | exact C160 | exact D56].
  Qed.

  (* r2 (         ,     ): goal 3 of aicA_mc2_ok at + 0x330 (no window): its context as `Show 3` printed it
     (                     ), image numerals by their AddrA names; the proof is the 11-15 tail, one goal *)
  Lemma aicA_mc2_t3 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' whave lc dc nx : Z),
    forall (Q : machine_state → Prop),
    forall (m : word → option byte),
    forall (j0 j00 j88 j160 j56 : list byte),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 : word),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp - 112 - 4096),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : 0 <= pd ∧ pd + 112 <= 2147450880 ∨ 17594333495296 <= pd ∧ pd + 112 <= 2 ^ 47),
    forall (PDA : pd + 112 <= lo ∨ sp <= pd),
    forall (PDI : AddrA.img_hi <= pd),
    forall (LI : AddrA.img_hi <= lo),
    forall (RIMG : rng RNG 65536 (AddrA.img_hi - 65536)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPD : rng RNG pd 112),
    forall (SVD : Z),
    forall (RPDS : rng RNG SVD 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S ∧ S + 7176 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 7176 <= 2 ^ 47),
    forall (SI : AddrA.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPD : pd + 112 <= S ∨ S + 7176 <= pd),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : 0 <= C ∧ C + 7176 <= 2147450880 ∨ 17594333495296 <= C ∧ C + 7176 <= 2 ^ 47),
    forall (CI : AddrA.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPD : pd + 112 <= C ∨ C + 7176 <= pd),
    forall (RC : rng RNG C 7176),
    forall (SVC : Z),
    forall (RCS : rng RNG SVC 897),
    forall (SC : S + 7176 <= C ∨ C + 7176 <= S),
    forall (m0 m1 m2 : word → option byte),
    forall (ST : stk psegs m2 lo (sp - 112)),
    forall (MI : mem_inv psegs m2),
    forall (FR : rw_cells psegs m2 (sp - 112) [CB 8 j0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (LD : rw_cells psegs m2 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]),
    forall (NX : rw_cells psegs m2 (S + 160) [C8 (Z_to_bv 64 nx)]),
    forall (SZS : u8ro psegs m2 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (C88 : rw_cells psegs m2 (C + 88) [CB 8 j88]),
    forall (C160 : rw_cells psegs m2 (C + 160) [CB 8 j160]),
    forall (SZC : u8ro psegs m2 SVC (repeat (Z_to_bv 8 0) 897)),
    forall (D56 : rw_cells psegs m2 (pd + 56) [CB 8 j56]),
    forall (SZD : u8ro psegs m2 SVD (repeat (Z_to_bv 8 0) 14)),
    forall (LCR : 0 <= lc < 2 ^ 64),
    forall (DCR : 0 <= dc < 2 ^ 64),
    forall (NXR : S + 1384 <= nx <= S + 1384 + 5776),
    forall (WPR : 0 <= W' < 2 ^ 64),
    forall (K0 : W' = 0 → ∀ m' : word → option byte, munch ([(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo sp → rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] → rw_cells psegs m' (C + 88) [C8 (Z_to_bv 64 0)] → rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))] → rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] → rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 C)] → ∀ y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word, Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (KW : W' ≠ 0 → ∀ (m' : word → option byte) (a3 a4 a5 : word), munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo (sp - 112) → rw_cells psegs m' (sp - 112) [CB 8 j0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] → rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] → rw_cells psegs m' (C + 88) [CB 8 j88] → rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))] → rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] → rw_cells psegs m' (pd + 56) [CB 8 j56] → shz0 psegs m' S 7176 → shz0 psegs m' C 7176 → shz0 psegs m' pd 112 → evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (AddrA.f_inflateCopy + 920)) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 C) (Z_to_bv 64 S) (Z_to_bv 64 W') (Z_to_bv 64 W) (Z_to_bv 64 whave) a3 a4 a5 y16 y17 y18 y19 (Z_to_bv 64 W') y21 (Z_to_bv 64 SHB) (Z_to_bv 64 pd) y24 y25 (Z_to_bv 64 (shadow_of (S + 88))) y27 y28 y29 y30 y31) F (Z_to_bv 64 AddrA.f___asan_memcpy) fc None m' (seg_rom psegs))),
    forall (LO0 : 0 <= lo),
    forall (SR : 0 < S ∧ S + 7176 <= 2 ^ 47),
    forall (CRR : 0 < C ∧ C + 7176 <= 2 ^ 47),
    forall (PDR : 0 < pd ∧ pd + 112 <= 2 ^ 47),
    forall (SVSB : 2147450880 <= SVS ∧ SVS + 897 <= 17594333495296),
    forall (SVCB : 2147450880 <= SVC ∧ SVC + 897 <= 17594333495296),
    forall (SVDB : 2147450880 <= SVD ∧ SVD + 14 <= 17594333495296),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (ESVC : id (SVC = C ≫ 3 + 2147450880)),
    forall (ESVD : id (SVD = pd ≫ 3 + 2147450880)),
    forall (W0 : W' = 0),
    forall (MU : munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168); (C + 88, C + 96); (pd + 56, pd + 64)] m m2),
    forall (WM : wmono psegs m m2),
    forall (RD : ov_read_bytes psegs m (wa (SVC + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (C0 : rw_cells psegs m2 C [C8 (Z_to_bv 64 pd)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 15)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegs m0 (wa (SVC + 15)) 1 = Some [Z_to_bv 8 0]),
    forall (RD2 : ov_read_bytes psegs m1 (wa (SVS + 16)) 1 = Some [Z_to_bv 8 0]),
    forall (RD3 : ov_read_bytes psegs m1 (wa (SVC + 16)) 1 = Some [Z_to_bv 8 0]),
    forall (CLD : rw_cells psegs m2 (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some (Z_to_bv 64 (C + 1384 - (S + 1384)))) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 pd)) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some y19) TEmpty) (Some (Z_to_bv 64 (C + 1384 - (S + 1384) + dc))) (TNode TEmpty (Some y27) TEmpty))) (Some y1) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some y25) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some y21) TEmpty) (Some (Z_to_bv 64 (S + 1384))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some y16) TEmpty) (Some (Z_to_bv 64 C)) (TNode TEmpty (Some y24) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 W')) TEmpty) (Some (Z_to_bv 64 (C + 128))) (TNode TEmpty (Some y28) TEmpty))) (Some (Z_to_bv 64 (sp - 112))) (TNode (TNode (TNode TEmpty (Some y18) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some (Z_to_bv 64 (SVS + 11))) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 (C + 1384))) (TNode TEmpty (Some y30) TEmpty))))) F (Z_to_bv 64 (addr! (AddrA.f_inflateCopy + 0x330))) fc None m2 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j00 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 m1 m2 ST MI FR LD NX SZS C88 C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 MU WM RD C0 RD0 RD1 RD2 RD3 CLD.
    (* next (+ 0x330): add a1,s1,160 ; srl a2 ; add a2 ; lbu shadow(S + 160) ; bnez ; add a2,s0,160 ; srl a5 ; add a5 ;
       lbu shadow(C + 160) ; bnez ; ld a1 = next ; sub a4,a4,a3 ; add a1,a4,a1 ; sd -> copy->next *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 160) 20. sh_rd SZS 20. zstep. zstep. if_false.
    zstep. zstep. zstep. sh_atx ESVC SVC C (C + 160) 20. sh_rd SZC 20. zstep. zstep. if_false.
    zstep. zstep. zstep. hideF PDM. hideF PDA. hideF SPD. hideF SM. zstep. unfold boxF in PDM, PDA, SPD, SM.
    replace (C + 1384 - (S + 1384) + nx) with (C + (nx - S)) in C160 by lia.
    (* beqz s4 *)
    zstep.
    brF_t KW0. clear KW0. lazymatch type of W0 with ?w = 0 => subst w end.
    (* no window (+ 0x39c): add a1,s0,88 ; srl a2 ; add a2 ; lbu a2 = shadow(C + 88) ; bnez ;
       sd s4 -> copy->window ; j + 0x1f4: add a0,a0,56 ; srl a1 ; add a1 ; lbu shadow(pd + 56) ; bnez ;
       sd s0 -> dest->state ; j + 0x214 ; the epilogue (a0 := a2 = 0) *)
    zstep. zstep. zstep. sh_atx ESVC SVC C (C + 88) 11. sh_rd SZC 11. zstep. zstep. if_false. hideF PDM. hideF PDA. hideF SPD. hideF SM. zstep. unfold boxF in PDM, PDA, SPD, SM. zstep.
    zstep. zstep. zstep. sh_atx ESVD SVD pd (pd + 56) 7. sh_rd SZD 7. zstep. zstep. if_false. hideF SM. hideF CM. hideF SC. zstep. unfold boxF in SM, CM, SC. zstep.
    ic_ret FR ST sp. replace (sp - 112 + 112) with sp by lia.
    eapply K0; [reflexivity | exact MU | exact WM | exact MI | exact ST | exact C0 | exact C88 | exact CLD
               | exact C160 | exact D56].
  Qed.

  (* r2 (         ,     ): goal 4 of aicA_mc2_ok at + 0x330 (a window): its context as `Show 4` printed it
     (                     ), image numerals by their AddrA names; the proof is the 11-15 tail, one goal *)
  Lemma aicA_mc2_t4 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' whave lc dc nx : Z),
    forall (Q : machine_state → Prop),
    forall (m : word → option byte),
    forall (j0 j00 j88 j160 j56 : list byte),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 : word),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp - 112 - 4096),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : 0 <= pd ∧ pd + 112 <= 2147450880 ∨ 17594333495296 <= pd ∧ pd + 112 <= 2 ^ 47),
    forall (PDA : pd + 112 <= lo ∨ sp <= pd),
    forall (PDI : AddrA.img_hi <= pd),
    forall (LI : AddrA.img_hi <= lo),
    forall (RIMG : rng RNG 65536 (AddrA.img_hi - 65536)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPD : rng RNG pd 112),
    forall (SVD : Z),
    forall (RPDS : rng RNG SVD 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S ∧ S + 7176 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 7176 <= 2 ^ 47),
    forall (SI : AddrA.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPD : pd + 112 <= S ∨ S + 7176 <= pd),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : 0 <= C ∧ C + 7176 <= 2147450880 ∨ 17594333495296 <= C ∧ C + 7176 <= 2 ^ 47),
    forall (CI : AddrA.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPD : pd + 112 <= C ∨ C + 7176 <= pd),
    forall (RC : rng RNG C 7176),
    forall (SVC : Z),
    forall (RCS : rng RNG SVC 897),
    forall (SC : S + 7176 <= C ∨ C + 7176 <= S),
    forall (m0 : word → option byte),
    forall (ST : stk psegs m0 lo (sp - 112)),
    forall (MI : mem_inv psegs m0),
    forall (FR : rw_cells psegs m0 (sp - 112) [CB 8 j0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (LD : rw_cells psegs m0 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]),
    forall (NX : rw_cells psegs m0 (S + 160) [C8 (Z_to_bv 64 nx)]),
    forall (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (C88 : rw_cells psegs m0 (C + 88) [CB 8 j88]),
    forall (CLD : rw_cells psegs m0 (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))]),
    forall (C160 : rw_cells psegs m0 (C + 160) [CB 8 j160]),
    forall (SZC : u8ro psegs m0 SVC (repeat (Z_to_bv 8 0) 897)),
    forall (D56 : rw_cells psegs m0 (pd + 56) [CB 8 j56]),
    forall (SZD : u8ro psegs m0 SVD (repeat (Z_to_bv 8 0) 14)),
    forall (LCR : 0 <= lc < 2 ^ 64),
    forall (DCR : 0 <= dc < 2 ^ 64),
    forall (NXR : S + 1384 <= nx <= S + 1384 + 5776),
    forall (WPR : 0 <= W' < 2 ^ 64),
    forall (K0 : W' = 0 → ∀ m' : word → option byte, munch ([(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo sp → rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] → rw_cells psegs m' (C + 88) [C8 (Z_to_bv 64 0)] → rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))] → rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] → rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 C)] → ∀ y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word, Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (KW : W' ≠ 0 → ∀ (m' : word → option byte) (a3 a4 a5 : word), munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo (sp - 112) → rw_cells psegs m' (sp - 112) [CB 8 j0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] → rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] → rw_cells psegs m' (C + 88) [CB 8 j88] → rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))] → rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] → rw_cells psegs m' (pd + 56) [CB 8 j56] → shz0 psegs m' S 7176 → shz0 psegs m' C 7176 → shz0 psegs m' pd 112 → evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (AddrA.f_inflateCopy + 920)) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 C) (Z_to_bv 64 S) (Z_to_bv 64 W') (Z_to_bv 64 W) (Z_to_bv 64 whave) a3 a4 a5 y16 y17 y18 y19 (Z_to_bv 64 W') y21 (Z_to_bv 64 SHB) (Z_to_bv 64 pd) y24 y25 (Z_to_bv 64 (shadow_of (S + 88))) y27 y28 y29 y30 y31) F (Z_to_bv 64 AddrA.f___asan_memcpy) fc None m' (seg_rom psegs))),
    forall (LO0 : 0 <= lo),
    forall (SR : 0 < S ∧ S + 7176 <= 2 ^ 47),
    forall (CRR : 0 < C ∧ C + 7176 <= 2 ^ 47),
    forall (PDR : 0 < pd ∧ pd + 112 <= 2 ^ 47),
    forall (SVSB : 2147450880 <= SVS ∧ SVS + 897 <= 17594333495296),
    forall (SVCB : 2147450880 <= SVC ∧ SVC + 897 <= 17594333495296),
    forall (SVDB : 2147450880 <= SVD ∧ SVD + 14 <= 17594333495296),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (ESVC : id (SVC = C ≫ 3 + 2147450880)),
    forall (ESVD : id (SVD = pd ≫ 3 + 2147450880)),
    forall (W0 : W' ≠ 0),
    forall (WHC : rw_cells psegs m0 (S + 76) [C4 (Z_to_bv 64 whave)]),
    forall (W88 : rw_cells psegs m0 (S + 88) [C8 (Z_to_bv 64 W)]),
    forall (WHR : 0 <= whave < 2 ^ 32),
    forall (MU : munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m0),
    forall (WM : wmono psegs m m0),
    forall (RD : ov_read_bytes psegs m (wa (SVC + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (C0 : rw_cells psegs m0 C [C8 (Z_to_bv 64 pd)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 15)) 1 = Some [Z_to_bv 8 0]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some y15) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 pd)) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some y19) TEmpty) (Some (Z_to_bv 64 (S + 7156))) (TNode TEmpty (Some y27) TEmpty))) (Some y1) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some y25) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some y21) TEmpty) (Some (Z_to_bv 64 (S + 1384))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some y16) TEmpty) (Some (Z_to_bv 64 C)) (TNode TEmpty (Some y24) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 W')) TEmpty) (Some (Z_to_bv 64 lc)) (TNode TEmpty (Some y28) TEmpty))) (Some (Z_to_bv 64 (sp - 112))) (TNode (TNode (TNode TEmpty (Some y18) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some (Z_to_bv 64 (SVS + 11))) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 (C + 1384))) (TNode TEmpty (Some y30) TEmpty))))) F (Z_to_bv 64 (addr! (AddrA.f_inflateCopy + 0x330))) fc None m0 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j00 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 WHC W88 WHR MU WM RD C0 RD0.
    (* next (+ 0x330): add a1,s1,160 ; srl a2 ; add a2 ; lbu shadow(S + 160) ; bnez ; add a2,s0,160 ; srl a5 ; add a5 ;
       lbu shadow(C + 160) ; bnez ; ld a1 = next ; sub a4,a4,a3 ; add a1,a4,a1 ; sd -> copy->next *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 160) 20. sh_rd SZS 20. zstep. zstep. if_false.
    zstep. zstep. zstep. sh_atx ESVC SVC C (C + 160) 20. sh_rd SZC 20. zstep. zstep. if_false.
    zstep. zstep. zstep. hideF PDM. hideF PDA. hideF SPD. hideF SM. zstep. unfold boxF in PDM, PDA, SPD, SM.
    replace (C + 1384 - (S + 1384) + nx) with (C + (nx - S)) in C160 by lia.
    (* beqz s4 *)
    zstep.
    brF_f KW0. clear KW0.
    (* a window (+ 0x36c): lbu shadow(S + 88) via s10 ; bnez ; add a0,s1,76 ; srl a1 ; add a1 ;
       lb shadow(S + 76) ; ld a1 = state->window ; bnez a2 ; lwu a2 = whave ; mv a0,s4 ; jal __asan_memcpy *)
    sh_rd SZS 11. zstep. zstep. if_false.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep. rewrite ?(sxb_small 0) by lia.
    zstep. zstep. if_false. zstep. zstep. zstep.
    (* the window's memcpy: a2 = whave ; s10 back as the shadow of S + 88 *)
    replace (zx32 (Z_to_bv 64 whave)) with (Z_to_bv 64 whave)
      by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
    replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S);
          [exact S8 | clear - S0; lia | exact E' | clear - S0; lia | clear - S0; lia]).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZS1 : shz0 psegs mm S 7176) end.
    { unfold shz0; rewrite (nshz_al S 7176) by (clear - S0 S8; first [exact S8| reflexivity| lia]).
      change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS. }
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZC1 : shz0 psegs mm C 7176) end.
    { unfold shz0; rewrite (nshz_al C 7176) by (clear - CC0 CC8; first [exact CC8| reflexivity| lia]).
      change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVC; rewrite <- ESVC; exact SZC. }
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZD1 : shz0 psegs mm pd 112) end.
    { unfold shz0; rewrite (nshz_al pd 112) by (clear - PD0 PD8; first [exact PD8| reflexivity| lia]).
      change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVD; rewrite <- ESVD; exact SZD. }
    eapply KW; [ assumption | exact MU | exact WM | exact MI | exact ST | exact FR | exact C0 | exact C88
               | exact CLD | exact C160 | exact D56 | exact SZS1 | exact SZC1 | exact SZD1 ].
  Qed.

  (* r2 (         ,     ): goal 5 of aicA_mc2_ok at + 0x330 (a window): its context as `Show 5` printed it
     (                     ), image numerals by their AddrA names; the proof is the 11-15 tail, one goal *)
  Lemma aicA_mc2_t5 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' whave lc dc nx : Z),
    forall (Q : machine_state → Prop),
    forall (m : word → option byte),
    forall (j0 j00 j88 j160 j56 : list byte),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 : word),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp - 112 - 4096),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : 0 <= pd ∧ pd + 112 <= 2147450880 ∨ 17594333495296 <= pd ∧ pd + 112 <= 2 ^ 47),
    forall (PDA : pd + 112 <= lo ∨ sp <= pd),
    forall (PDI : AddrA.img_hi <= pd),
    forall (LI : AddrA.img_hi <= lo),
    forall (RIMG : rng RNG 65536 (AddrA.img_hi - 65536)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPD : rng RNG pd 112),
    forall (SVD : Z),
    forall (RPDS : rng RNG SVD 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S ∧ S + 7176 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 7176 <= 2 ^ 47),
    forall (SI : AddrA.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPD : pd + 112 <= S ∨ S + 7176 <= pd),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : 0 <= C ∧ C + 7176 <= 2147450880 ∨ 17594333495296 <= C ∧ C + 7176 <= 2 ^ 47),
    forall (CI : AddrA.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPD : pd + 112 <= C ∨ C + 7176 <= pd),
    forall (RC : rng RNG C 7176),
    forall (SVC : Z),
    forall (RCS : rng RNG SVC 897),
    forall (SC : S + 7176 <= C ∨ C + 7176 <= S),
    forall (m0 m1 m2 : word → option byte),
    forall (ST : stk psegs m2 lo (sp - 112)),
    forall (MI : mem_inv psegs m2),
    forall (FR : rw_cells psegs m2 (sp - 112) [CB 8 j0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (LD : rw_cells psegs m2 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]),
    forall (NX : rw_cells psegs m2 (S + 160) [C8 (Z_to_bv 64 nx)]),
    forall (SZS : u8ro psegs m2 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (C88 : rw_cells psegs m2 (C + 88) [CB 8 j88]),
    forall (C160 : rw_cells psegs m2 (C + 160) [CB 8 j160]),
    forall (SZC : u8ro psegs m2 SVC (repeat (Z_to_bv 8 0) 897)),
    forall (D56 : rw_cells psegs m2 (pd + 56) [CB 8 j56]),
    forall (SZD : u8ro psegs m2 SVD (repeat (Z_to_bv 8 0) 14)),
    forall (LCR : 0 <= lc < 2 ^ 64),
    forall (DCR : 0 <= dc < 2 ^ 64),
    forall (NXR : S + 1384 <= nx <= S + 1384 + 5776),
    forall (WPR : 0 <= W' < 2 ^ 64),
    forall (K0 : W' = 0 → ∀ m' : word → option byte, munch ([(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo sp → rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] → rw_cells psegs m' (C + 88) [C8 (Z_to_bv 64 0)] → rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))] → rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] → rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 C)] → ∀ y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word, Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (KW : W' ≠ 0 → ∀ (m' : word → option byte) (a3 a4 a5 : word), munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo (sp - 112) → rw_cells psegs m' (sp - 112) [CB 8 j0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] → rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] → rw_cells psegs m' (C + 88) [CB 8 j88] → rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))] → rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] → rw_cells psegs m' (pd + 56) [CB 8 j56] → shz0 psegs m' S 7176 → shz0 psegs m' C 7176 → shz0 psegs m' pd 112 → evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (AddrA.f_inflateCopy + 920)) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 C) (Z_to_bv 64 S) (Z_to_bv 64 W') (Z_to_bv 64 W) (Z_to_bv 64 whave) a3 a4 a5 y16 y17 y18 y19 (Z_to_bv 64 W') y21 (Z_to_bv 64 SHB) (Z_to_bv 64 pd) y24 y25 (Z_to_bv 64 (shadow_of (S + 88))) y27 y28 y29 y30 y31) F (Z_to_bv 64 AddrA.f___asan_memcpy) fc None m' (seg_rom psegs))),
    forall (LO0 : 0 <= lo),
    forall (SR : 0 < S ∧ S + 7176 <= 2 ^ 47),
    forall (CRR : 0 < C ∧ C + 7176 <= 2 ^ 47),
    forall (PDR : 0 < pd ∧ pd + 112 <= 2 ^ 47),
    forall (SVSB : 2147450880 <= SVS ∧ SVS + 897 <= 17594333495296),
    forall (SVCB : 2147450880 <= SVC ∧ SVC + 897 <= 17594333495296),
    forall (SVDB : 2147450880 <= SVD ∧ SVD + 14 <= 17594333495296),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (ESVC : id (SVC = C ≫ 3 + 2147450880)),
    forall (ESVD : id (SVD = pd ≫ 3 + 2147450880)),
    forall (W0 : W' ≠ 0),
    forall (WHC : rw_cells psegs m2 (S + 76) [C4 (Z_to_bv 64 whave)]),
    forall (W88 : rw_cells psegs m2 (S + 88) [C8 (Z_to_bv 64 W)]),
    forall (WHR : 0 <= whave < 2 ^ 32),
    forall (MU : munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m2),
    forall (WM : wmono psegs m m2),
    forall (RD : ov_read_bytes psegs m (wa (SVC + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (C0 : rw_cells psegs m2 C [C8 (Z_to_bv 64 pd)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 15)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegs m0 (wa (SVC + 15)) 1 = Some [Z_to_bv 8 0]),
    forall (RD2 : ov_read_bytes psegs m1 (wa (SVS + 16)) 1 = Some [Z_to_bv 8 0]),
    forall (RD3 : ov_read_bytes psegs m1 (wa (SVC + 16)) 1 = Some [Z_to_bv 8 0]),
    forall (CLD : rw_cells psegs m2 (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some (Z_to_bv 64 (C + 1384 - (S + 1384)))) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 pd)) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some y19) TEmpty) (Some (Z_to_bv 64 (C + 1384 - (S + 1384) + dc))) (TNode TEmpty (Some y27) TEmpty))) (Some y1) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some y25) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some y21) TEmpty) (Some (Z_to_bv 64 (S + 1384))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some y16) TEmpty) (Some (Z_to_bv 64 C)) (TNode TEmpty (Some y24) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 W')) TEmpty) (Some (Z_to_bv 64 (C + 128))) (TNode TEmpty (Some y28) TEmpty))) (Some (Z_to_bv 64 (sp - 112))) (TNode (TNode (TNode TEmpty (Some y18) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some (Z_to_bv 64 (SVS + 11))) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 (C + 1384))) (TNode TEmpty (Some y30) TEmpty))))) F (Z_to_bv 64 (addr! (AddrA.f_inflateCopy + 0x330))) fc None m2 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j00 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 m1 m2 ST MI FR LD NX SZS C88 C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 WHC W88 WHR MU WM RD C0 RD0 RD1 RD2 RD3 CLD.
    (* next (+ 0x330): add a1,s1,160 ; srl a2 ; add a2 ; lbu shadow(S + 160) ; bnez ; add a2,s0,160 ; srl a5 ; add a5 ;
       lbu shadow(C + 160) ; bnez ; ld a1 = next ; sub a4,a4,a3 ; add a1,a4,a1 ; sd -> copy->next *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 160) 20. sh_rd SZS 20. zstep. zstep. if_false.
    zstep. zstep. zstep. sh_atx ESVC SVC C (C + 160) 20. sh_rd SZC 20. zstep. zstep. if_false.
    zstep. zstep. zstep. hideF PDM. hideF PDA. hideF SPD. hideF SM. zstep. unfold boxF in PDM, PDA, SPD, SM.
    replace (C + 1384 - (S + 1384) + nx) with (C + (nx - S)) in C160 by lia.
    (* beqz s4 *)
    zstep.
    brF_f KW0. clear KW0.
    (* a window (+ 0x36c): lbu shadow(S + 88) via s10 ; bnez ; add a0,s1,76 ; srl a1 ; add a1 ;
       lb shadow(S + 76) ; ld a1 = state->window ; bnez a2 ; lwu a2 = whave ; mv a0,s4 ; jal __asan_memcpy *)
    sh_rd SZS 11. zstep. zstep. if_false.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep. rewrite ?(sxb_small 0) by lia.
    zstep. zstep. if_false. zstep. zstep. zstep.
    (* the window's memcpy: a2 = whave ; s10 back as the shadow of S + 88 *)
    replace (zx32 (Z_to_bv 64 whave)) with (Z_to_bv 64 whave)
      by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
    replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S);
          [exact S8 | clear - S0; lia | exact E' | clear - S0; lia | clear - S0; lia]).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZS1 : shz0 psegs mm S 7176) end.
    { unfold shz0; rewrite (nshz_al S 7176) by (clear - S0 S8; first [exact S8| reflexivity| lia]).
      change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS. }
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZC1 : shz0 psegs mm C 7176) end.
    { unfold shz0; rewrite (nshz_al C 7176) by (clear - CC0 CC8; first [exact CC8| reflexivity| lia]).
      change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVC; rewrite <- ESVC; exact SZC. }
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZD1 : shz0 psegs mm pd 112) end.
    { unfold shz0; rewrite (nshz_al pd 112) by (clear - PD0 PD8; first [exact PD8| reflexivity| lia]).
      change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVD; rewrite <- ESVD; exact SZD. }
    eapply KW; [ assumption | exact MU | exact WM | exact MI | exact ST | exact FR | exact C0 | exact C88
               | exact CLD | exact C160 | exact D56 | exact SZS1 | exact SZC1 | exact SZD1 ].
  Qed.

  (* r2 (         ,     ): goal 6 of aicA_mc2_ok at + 0x330 (a window): its context as `Show 6` printed it
     (                     ), image numerals by their AddrA names; the proof is the 11-15 tail, one goal *)
  Lemma aicA_mc2_t6 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' whave lc dc nx : Z),
    forall (Q : machine_state → Prop),
    forall (m : word → option byte),
    forall (j0 j00 j88 j160 j56 : list byte),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 : word),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : 17594333495296 <= sp - 112 - 4096),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : 0 <= pd ∧ pd + 112 <= 2147450880 ∨ 17594333495296 <= pd ∧ pd + 112 <= 2 ^ 47),
    forall (PDA : pd + 112 <= lo ∨ sp <= pd),
    forall (PDI : AddrA.img_hi <= pd),
    forall (LI : AddrA.img_hi <= lo),
    forall (RIMG : rng RNG 65536 (AddrA.img_hi - 65536)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPD : rng RNG pd 112),
    forall (SVD : Z),
    forall (RPDS : rng RNG SVD 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S ∧ S + 7176 <= 2147450880 ∨ 17594333495296 <= S ∧ S + 7176 <= 2 ^ 47),
    forall (SI : AddrA.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPD : pd + 112 <= S ∨ S + 7176 <= pd),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : 0 <= C ∧ C + 7176 <= 2147450880 ∨ 17594333495296 <= C ∧ C + 7176 <= 2 ^ 47),
    forall (CI : AddrA.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPD : pd + 112 <= C ∨ C + 7176 <= pd),
    forall (RC : rng RNG C 7176),
    forall (SVC : Z),
    forall (RCS : rng RNG SVC 897),
    forall (SC : S + 7176 <= C ∨ C + 7176 <= S),
    forall (m0 : word → option byte),
    forall (ST : stk psegs m0 lo (sp - 112)),
    forall (MI : mem_inv psegs m0),
    forall (FR : rw_cells psegs m0 (sp - 112) [CB 8 j0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (LD : rw_cells psegs m0 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]),
    forall (NX : rw_cells psegs m0 (S + 160) [C8 (Z_to_bv 64 nx)]),
    forall (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (C88 : rw_cells psegs m0 (C + 88) [CB 8 j88]),
    forall (CLD : rw_cells psegs m0 (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))]),
    forall (C160 : rw_cells psegs m0 (C + 160) [CB 8 j160]),
    forall (SZC : u8ro psegs m0 SVC (repeat (Z_to_bv 8 0) 897)),
    forall (D56 : rw_cells psegs m0 (pd + 56) [CB 8 j56]),
    forall (SZD : u8ro psegs m0 SVD (repeat (Z_to_bv 8 0) 14)),
    forall (LCR : 0 <= lc < 2 ^ 64),
    forall (DCR : 0 <= dc < 2 ^ 64),
    forall (NXR : S + 1384 <= nx <= S + 1384 + 5776),
    forall (WPR : 0 <= W' < 2 ^ 64),
    forall (K0 : W' = 0 → ∀ m' : word → option byte, munch ([(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo sp → rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] → rw_cells psegs m' (C + 88) [C8 (Z_to_bv 64 0)] → rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))] → rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] → rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 C)] → ∀ y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word, Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (KW : W' ≠ 0 → ∀ (m' : word → option byte) (a3 a4 a5 : word), munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m' → wmono psegs m m' → mem_inv psegs m' → stk psegs m' lo (sp - 112) → rw_cells psegs m' (sp - 112) [CB 8 j0; C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] → rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] → rw_cells psegs m' (C + 88) [CB 8 j88] → rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebase_dcA S C lc dc))] → rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] → rw_cells psegs m' (pd + 56) [CB 8 j56] → shz0 psegs m' S 7176 → shz0 psegs m' C 7176 → shz0 psegs m' pd 112 → evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (AddrA.f_inflateCopy + 920)) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 C) (Z_to_bv 64 S) (Z_to_bv 64 W') (Z_to_bv 64 W) (Z_to_bv 64 whave) a3 a4 a5 y16 y17 y18 y19 (Z_to_bv 64 W') y21 (Z_to_bv 64 SHB) (Z_to_bv 64 pd) y24 y25 (Z_to_bv 64 (shadow_of (S + 88))) y27 y28 y29 y30 y31) F (Z_to_bv 64 AddrA.f___asan_memcpy) fc None m' (seg_rom psegs))),
    forall (LO0 : 0 <= lo),
    forall (SR : 0 < S ∧ S + 7176 <= 2 ^ 47),
    forall (CRR : 0 < C ∧ C + 7176 <= 2 ^ 47),
    forall (PDR : 0 < pd ∧ pd + 112 <= 2 ^ 47),
    forall (SVSB : 2147450880 <= SVS ∧ SVS + 897 <= 17594333495296),
    forall (SVCB : 2147450880 <= SVC ∧ SVC + 897 <= 17594333495296),
    forall (SVDB : 2147450880 <= SVD ∧ SVD + 14 <= 17594333495296),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = S ≫ 3 + 2147450880)),
    forall (ESVC : id (SVC = C ≫ 3 + 2147450880)),
    forall (ESVD : id (SVD = pd ≫ 3 + 2147450880)),
    forall (W0 : W' ≠ 0),
    forall (WHC : rw_cells psegs m0 (S + 76) [C4 (Z_to_bv 64 whave)]),
    forall (W88 : rw_cells psegs m0 (S + 88) [C8 (Z_to_bv 64 W)]),
    forall (WHR : 0 <= whave < 2 ^ 32),
    forall (MU : munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m0),
    forall (WM : wmono psegs m m0),
    forall (RD : ov_read_bytes psegs m (wa (SVC + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (C0 : rw_cells psegs m0 C [C8 (Z_to_bv 64 pd)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 15)) 1 = Some [Z_to_bv 8 0]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some y15) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 pd)) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some y19) TEmpty) (Some (Z_to_bv 64 (S + 120))) (TNode TEmpty (Some y27) TEmpty))) (Some y1) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (Z_to_bv 64 S)) (TNode TEmpty (Some y25) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some y21) TEmpty) (Some (Z_to_bv 64 (S + 1384))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some y16) TEmpty) (Some (Z_to_bv 64 C)) (TNode TEmpty (Some y24) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 W')) TEmpty) (Some (Z_to_bv 64 lc)) (TNode TEmpty (Some y28) TEmpty))) (Some (Z_to_bv 64 (sp - 112))) (TNode (TNode (TNode TEmpty (Some y18) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some (Z_to_bv 64 (SVS + 11))) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty) (Some (Z_to_bv 64 (C + 1384))) (TNode TEmpty (Some y30) TEmpty))))) F (Z_to_bv 64 (addr! (AddrA.f_inflateCopy + 0x330))) fc None m0 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j00 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 WHC W88 WHR MU WM RD C0 RD0.
    (* next (+ 0x330): add a1,s1,160 ; srl a2 ; add a2 ; lbu shadow(S + 160) ; bnez ; add a2,s0,160 ; srl a5 ; add a5 ;
       lbu shadow(C + 160) ; bnez ; ld a1 = next ; sub a4,a4,a3 ; add a1,a4,a1 ; sd -> copy->next *)
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 160) 20. sh_rd SZS 20. zstep. zstep. if_false.
    zstep. zstep. zstep. sh_atx ESVC SVC C (C + 160) 20. sh_rd SZC 20. zstep. zstep. if_false.
    zstep. zstep. zstep. hideF PDM. hideF PDA. hideF SPD. hideF SM. zstep. unfold boxF in PDM, PDA, SPD, SM.
    replace (C + 1384 - (S + 1384) + nx) with (C + (nx - S)) in C160 by lia.
    (* beqz s4 *)
    zstep.
    brF_f KW0. clear KW0.
    (* a window (+ 0x36c): lbu shadow(S + 88) via s10 ; bnez ; add a0,s1,76 ; srl a1 ; add a1 ;
       lb shadow(S + 76) ; ld a1 = state->window ; bnez a2 ; lwu a2 = whave ; mv a0,s4 ; jal __asan_memcpy *)
    sh_rd SZS 11. zstep. zstep. if_false.
    zstep. zstep. zstep. sh_atx ESVS SVS S (S + 76) 9. sh_rd SZS 9. zstep. rewrite ?(sxb_small 0) by lia.
    zstep. zstep. if_false. zstep. zstep. zstep.
    (* the window's memcpy: a2 = whave ; s10 back as the shadow of S + 88 *)
    replace (zx32 (Z_to_bv 64 whave)) with (Z_to_bv 64 whave)
      by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
    replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880)
      by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S);
          [exact S8 | clear - S0; lia | exact E' | clear - S0; lia | clear - S0; lia]).
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZS1 : shz0 psegs mm S 7176) end.
    { unfold shz0; rewrite (nshz_al S 7176) by (clear - S0 S8; first [exact S8| reflexivity| lia]).
      change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS. }
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZC1 : shz0 psegs mm C 7176) end.
    { unfold shz0; rewrite (nshz_al C 7176) by (clear - CC0 CC8; first [exact CC8| reflexivity| lia]).
      change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVC; rewrite <- ESVC; exact SZC. }
    lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) => assert (SZD1 : shz0 psegs mm pd 112) end.
    { unfold shz0; rewrite (nshz_al pd 112) by (clear - PD0 PD8; first [exact PD8| reflexivity| lia]).
      change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVD; rewrite <- ESVD; exact SZD. }
    eapply KW; [ assumption | exact MU | exact WM | exact MI | exact ST | exact FR | exact C0 | exact C88
               | exact CLD | exact C160 | exact D56 | exact SZS1 | exact SZC1 | exact SZD1 ].
  Qed.

Lemma aicA_mc2_ok : aicA_mc2.
Proof.
  unfold aicA_mc2.
  intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j00 j88 j160 j56
    x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31
    GEO FP BS BC SC ST MI FR LD NX SZS C0 C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR WB.
  cbv zeta. intros K0 KW.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  destruct BS as (S0 & S8 & SM & SI & SLO & SPV & SPD & RS & RSS).
  destruct BC as (CC0 & CC8 & CM & CI & CLO & CPV & CPD & RC & RCS).
  unfold A_IC_RA_M2, A_IC_RA_M3, A_MEMCPY, aicA_frame, aicA_ret in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, PDM, CM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (CRR : 0 < C /\ C + 7176 <= 2 ^ 47) by (clear - CC0 CM; lia).
  assert (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47) by (clear - PD0 PDM; lia).
  (* the source z_stream is not read here: its facts only slow lia *)
  clear PV0 PV8 PVM PVA PI PDV SPV CPV RPV RPVS.
  unfold shz0 in SZS, SZC, SZD. rewrite (nshz_al S 7176) in SZS by (clear - S0 S8; first [exact S8| reflexivity| lia]).
  rewrite (nshz_al C 7176) in SZC by (clear - CC0 CC8; first [exact CC8| reflexivity| lia]).
  rewrite (nshz_al pd 112) in SZD by (clear - PD0 PD8; first [exact PD8| reflexivity| lia]).
  change (Z.to_nat (7176 / 8)) with 897%nat in SZS, SZC. change (Z.to_nat (112 / 8)) with 14%nat in SZD.
  unfold shadow_of in SZS, SZC, SZD, RSS, RCS, RPDS |- *. unfold SHB in SZS, SZC, SZD, RSS, RCS, RPDS |- *.
  change (7176 / 8) with 897 in RSS, RCS.
  assert (SVSB : 2147450880 <= Z.shiftr S 3 + 2147450880 /\ Z.shiftr S 3 + 2147450880 + 897 <= 17594333495296)
    by (clear - SR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVCB : 2147450880 <= Z.shiftr C 3 + 2147450880 /\ Z.shiftr C 3 + 2147450880 + 897 <= 17594333495296)
    by (clear - CRR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SVDB : 2147450880 <= Z.shiftr pd 3 + 2147450880 /\ Z.shiftr pd 3 + 2147450880 + 14 <= 17594333495296)
    by (clear - PDR; rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14) by (rewrite repeat_length; reflexivity).
  assert (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr S 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr S 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SVC := Z.shiftr C 3 + 2147450880) in *.
  assert (ESVC : id (SVC = Z.shiftr C 3 + 2147450880)) by reflexivity. clearbody SVC.
  set (SVD := Z.shiftr pd 3 + 2147450880) in *.
  assert (ESVD : id (SVD = Z.shiftr pd 3 + 2147450880)) by reflexivity. clearbody SVD.
  (* s10 = the shadow of S + 88 *)
  sh_atx ESVS SVS S (S + 88) 11.
  destruct (Z.eq_dec W' 0) as [W0|W0]; [clear WB| destruct (WB W0) as (WHC & W88 & WHR); clear WB].
  1: pose proof (munch_refl [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168); (C + 88, C + 96); (pd + 56, pd + 64)] m)
       as MU.
  2: pose proof (munch_refl [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m) as MU.
  all: pose proof (wmono_refl psegs m) as WM.
  (* + 0x28c: srl a0,s0,3 ; add a0,a0,s6 ; lbu shadow(C) ; bnez ; sd s7 -> copy->strm (dest is in s7) *)
  (* r2 (         ,     ): the 11-15 `all:` sentence here (6.3 s u, 2 goals) per goal, one step per sentence *)
  2: zstep. 2: zstep.
  2: replace (Z.shiftr C 3 + 2147450880) with (SVC + 0) by (unfold id in ESVC; rewrite ESVC; lia).
  2: sh_rd SZC 0. 2: zstep. 2: zstep. 2: if_false.
  2: hideF PDM. 2: hideF PDA. 2: hideF SPD. 2: hideF SM. 2: zstep. 2: unfold boxF in PDM, PDA, SPD, SM.   (* sd s7 -> copy->strm *)
  1: zstep. 1: zstep.
  1: replace (Z.shiftr C 3 + 2147450880) with (SVC + 0) by (unfold id in ESVC; rewrite ESVC; lia).
  1: sh_rd SZC 0. 1: zstep. 1: zstep. 1: if_false.
  1: hideF PDM. 1: hideF PDA. 1: hideF SPD. 1: hideF SM. 1: zstep. 1: unfold boxF in PDM, PDA, SPD, SM.   (* sd s7 -> copy->strm *)
  (* + 0x2a0: add a1,s1,120 ; srl a2 ; add a2 ; lbu shadow(S + 120) ; bnez ; mv a0,s7 ; ld a2 = lencode ;
     add a3 = S + 1384 ; add a4 = C + 1384 ; bltu a2,a3 *)
  all: zstep; zstep; zstep; sh_atx ESVS SVS S (S + 120) 15; sh_rd SZS 15; zstep; zstep; if_false;
       zstep; zstep; zstep; zstep; zstep.
  (* lencode below codes[] (taken: to + 0x330, PAST BOTH STORES) ; else lui ; addw ; add a1 = S + 7156 ;
     bltu a1,a2: above (taken: to + 0x330) ; else inside *)
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KL1; zify_cond KL1 end.
  2,4: (zstep; zstep; zstep; zstep;
        lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KL2; zify_cond KL2 end).
  (* inside (+ 0x2d8): add a1,s0,120 ; srl a5 ; add a5 ; lbu shadow(C + 120) ; bnez ; sub a2,a2,a3 ; add a2,a4,a2 ;
     sd -> copy->lencode ; add a1,s1,128 ; srl a2 ; add a2 ; lbu shadow(S + 128) ; bnez ; add a2,s0,128 ; srl a5 ;
     add a5 ; lbu shadow(C + 128) ; bnez ; ld a1 = distcode ; sub a5,a4,a3 ; add a1,a5,a1 ; sd -> copy->distcode:
     THE ORIGINAL MOVES distcode HERE, UNDER lencode's TEST *)
  (* r2 (         ,     ): lencode inside codes[] (the pc is + 0x2d8) is goals 3 and 5 (checked); the 11-15 `all:`
     lazymatch here (11.3 s u) per goal, one step per sentence *)
  5: let pin := eval vm_compute in (AddrA.f_inflateCopy + 0x2d8) in
     lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pin) _ _ _ _) => idtac end.
  5: zstep. 5: zstep. 5: zstep. 5: sh_atx ESVC SVC C (C + 120) 15. 5: sh_rd SZC 15. 5: zstep. 5: zstep. 5: if_false.
  5: zstep. 5: zstep. 5: hideF PDM. 5: hideF PDA. 5: hideF SPD. 5: hideF SM. 5: zstep. 5: unfold boxF in PDM, PDA, SPD, SM.
  5: zstep. 5: zstep. 5: zstep. 5: sh_atx ESVS SVS S (S + 128) 16. 5: sh_rd SZS 16. 5: zstep. 5: zstep. 5: if_false.
  5: zstep. 5: zstep. 5: zstep. 5: sh_atx ESVC SVC C (C + 128) 16. 5: sh_rd SZC 16. 5: zstep. 5: zstep. 5: if_false.
  5: zstep. 5: zstep. 5: zstep. 5: hideF PDM. 5: hideF PDA. 5: hideF SPD. 5: hideF SM. 5: zstep. 5: unfold boxF in PDM, PDA, SPD, SM.
  3: let pin := eval vm_compute in (AddrA.f_inflateCopy + 0x2d8) in
     lazymatch goal with |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pin) _ _ _ _) => idtac end.
  3: zstep. 3: zstep. 3: zstep. 3: sh_atx ESVC SVC C (C + 120) 15. 3: sh_rd SZC 15. 3: zstep. 3: zstep. 3: if_false.
  3: zstep. 3: zstep. 3: hideF PDM. 3: hideF PDA. 3: hideF SPD. 3: hideF SM. 3: zstep. 3: unfold boxF in PDM, PDA, SPD, SM.
  3: zstep. 3: zstep. 3: zstep. 3: sh_atx ESVS SVS S (S + 128) 16. 3: sh_rd SZS 16. 3: zstep. 3: zstep. 3: if_false.
  3: zstep. 3: zstep. 3: zstep. 3: sh_atx ESVC SVC C (C + 128) 16. 3: sh_rd SZC 16. 3: zstep. 3: zstep. 3: if_false.
  3: zstep. 3: zstep. 3: zstep. 3: hideF PDM. 3: hideF PDA. 3: hideF SPD. 3: hideF SM. 3: zstep. 3: unfold boxF in PDM, PDA, SPD, SM.
  (* the two cells of copy + 120 as A_icStmt states them: inside, both moved; outside, both kept *)
  all: first [ rewrite <- (rebaseA_in2 S C lc ltac:(lia)) in CLD; rewrite <- (rebase_dcA_in S C lc dc ltac:(lia)) in CLD
             | rewrite <- (rebaseA_out S C lc ltac:(lia)) in CLD; rewrite <- (rebase_dcA_out S C lc dc ltac:(lia)) in CLD ].
  all: clear KL1; try clear KL2.
  (* r2 (         ,     ): from + 0x330 on, each of the six goals is the Section lemma aicA_mc2_t<i> above (the one
     Qed of the 11-15 proof was 3.9 s u), closed from the last goal to the first *)
  6: exact (aicA_mc2_t6 RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j00 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 WHC W88 WHR MU WM RD C0 RD0).
  5: exact (aicA_mc2_t5 RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j00 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 m1 m2 ST MI FR LD NX SZS C88 C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 WHC W88 WHR MU WM RD C0 RD0 RD1 RD2 RD3 CLD).
  4: exact (aicA_mc2_t4 RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j00 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 WHC W88 WHR MU WM RD C0 RD0).
  3: exact (aicA_mc2_t3 RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j00 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 m1 m2 ST MI FR LD NX SZS C88 C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 MU WM RD C0 RD0 RD1 RD2 RD3 CLD).
  2: exact (aicA_mc2_t2 RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j00 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 MU WM RD C0 RD0).
  1: exact (aicA_mc2_t1 RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j00 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y18 y19 y21 y24 y25 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 MU WM RD C0 RD0).
Qed.
End Walk2.
