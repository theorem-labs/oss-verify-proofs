(*            (shared C5               , rules                ):                          ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET +      (         ,                              helper, item ICOPY;            row 29;           ):
                     (                  ): port_r4 +            , then retarget_r5 +            , one file per call:
   NO image literal (every address goes through AddrA names, which the port maps to AddrAU); no 6-8 digit decimal
   that is an image value (only 2^23 and listing line numbers in comments);                                       
   inflateCopy api-driver.asan-ubsan vs                EQUAL (338/338), so the 17b Both code offsets hold on AU.
   The data the walks read (the .got shadow-base cell, image bytes) come from the placed AU image facts (DAUImg,
   RtCellsA), so the AU build checks them; no image-data literal stands in the text.
   NO STATEMENT CHANGED.     , proof text only: each `lazymatch goal` dispatch only poses a branch marker (icf2_ins / icf2_win /
   icf2_now := True) and the branch chain runs one step per sentence on the marked goals (the marker test written
   out: a step passed as an argument runs at the call); the store steps hide the placement disjunctions they do
   not need (boxF / hideF, the placed DUA twin's method,          ); aicA_mc2_ok's Qed (3.1-3.7 s u) cut at
   `next` (+ 0x3b4) into the six Section lemmas aicA_mc2_t1 .. t6 (statements = the six goals as a       build
   printed them,                 +          , image numerals as AddrAU names, KHIGH by LibA.Shadow.KHIGH). *)
(* over: NEW rel D17b/Both/DUA/Zi/A_icF2.v (the mover left none; no moved copy); made from the patched lead tree's Both/DUA/Zi/A_icF2.v                                  and the 17b listing                                 ;       's edition s1-e3 = s1-e2                                  + this line only *)
(* 17b Both TEXT D17b/Both/DUA/Zi/A_icF2.v, EDITION s1-e2 (       (                ), seat of              on loan to
               ;           ; a trial edition of a hand text; UNREAD; nothing is called proved). A NEW REL IN THE 17b
   TREE: the mover left this text out (it walks the one stretch of inflateCopy whose code differs at the delivered
   image).             patched      tree's                               (unit-d's walk of aicA_mc2), re-walked over the
   17b listing                                                                  , `<inflateCopy>` at        ,
   l.120785-       (+ 0x2cc .. + 0x460) and the epilogue; statement: A_icStmt s1-e1's aicA_mc2 (FORM A).
   WHAT DIFFERS FROM THE PATCHED WALK (my read-only hand-in of          , the stretch map's seven ranges):
   - the two skip branches of lencode's range test (+ 0x304, + 0x334) go to `next` (+ 0x3b4), PAST distcode: with
     lencode outside the source's codes[] distcode is left as memcpy copied it;
   - patch 02's own range test of distcode (the patched + 0x384 .. + 0x3b4, thirteen rows) is GONE; distcode's read
     (+ 0x36c .. + 0x380) and its rebase (+ 0x384 .. + 0x3b0) stand INSIDE lencode's in-table path; the rebase reuses
     a4 = ~(C + 1384) from lencode's no-wrap check (no second `not`);
   - so on the in-table path UBSan's two checks of distcode (index <= 1444; no wrap) need distcode in the table, and on
     the two out paths the copy's distcode cell equals `rebaseA S C dc` only when distcode is outside: BOTH from the
     statement's new premise (lencode in the table exactly when distcode is), kept under `id` away from lia;
   - registers only: lencode's rebase (a5 for a4, a4 for a5, a6 for the shadow byte), distcode's read (a5);
   - every pc after the stretch is 56 lower (the window's memcpy returns to + 0x434).
   The paths are the 17b tree's (`D17b.Both`). No address of runtime or library data is written here: code offsets
   through AddrAU.f_inflateCopy only. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (*            addr! in the      cut lemmas *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_rkKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_icStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_icF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** the shared epilogue (+ 0x250): mv a0,a1 ; the 13 restores ; add sp,sp,112 ; ret *)
Local Ltac ic_ret FR ST sp := do 15 zstep; release_frame FR ST sp; zstep; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done.

(** a branch to `unimp` that does not go: lia over the zified condition, or after Z.div_mod_to_equations *)
Local Ltac trap_f K := first [ brF_f K | brF_f_by K ltac:(Z.div_mod_to_equations; lia) ]; clear K.

(**      (         ): branch markers. The 11-15 text runs each branch of a `lazymatch goal` dispatch as ONE chain over
    all its goals (14.7 s / 15.7 s u per sentence). Here the dispatch sentence only poses a marker of the branch, and
    each step of the branch's chain is its own sentence, run on the goals that carry that marker
    (`lazymatch goal with | _ : icf2_x |- _ => (step) | _ => idtac end`: no marker = no step). The markers are `True`
    under three local names, so the matching is syntactic and never confused. The test is written out in each sentence:
    a step passed to an Ltac function or a Tactic Notation as an argument ran at the call, on every goal (rounds ic3 /
    ic4). *)
Local Definition icf2_ins : Prop := True.
Local Definition icf2_win : Prop := True.
Local Definition icf2_now : Prop := True.
(* the store box (the placed DUA twin's boxF / hideF,          ): a hidden disjunction is an atom to lia *)
Local Definition boxF (P : Prop) : Prop := P.
Local Ltac hideF H := let T := type of H in change (boxF T) in H.

Section Walk2.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.

  (**                (AU speed edition): a Qed cut of the theorem below, its goal 1 of 6 at the cut line; the
      statement is the proof state there (printed by a       build), its proof the original tactics *)
  Lemma aicA_mc2_t1 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' whave lc dc nx : Z),
    forall (Q : machine_state -> Prop),
    forall (m : word -> option byte),
    forall (j0 j88 j160 j56 : list byte),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= sp - 112 - 4096),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : 0 <= pd /\ pd + 112 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= pd /\ pd + 112 <= 2 ^ 47),
    forall (PDA : pd + 112 <= lo \/ sp <= pd),
    forall (PDI : AddrAU.img_hi <= pd),
    forall (LI : AddrAU.img_hi <= lo),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPD : rng RNG pd 112),
    forall (SVD : Z),
    forall (RPDS : rng RNG SVD 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= S /\ S + 7176 <= 2 ^ 47),
    forall (SI : AddrAU.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPD : pd + 112 <= S \/ S + 7176 <= pd),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : 0 <= C /\ C + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= C /\ C + 7176 <= 2 ^ 47),
    forall (CI : AddrAU.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPD : pd + 112 <= C \/ C + 7176 <= pd),
    forall (RC : rng RNG C 7176),
    forall (SVC : Z),
    forall (RCS : rng RNG SVC 897),
    forall (SC : S + 7176 <= C \/ C + 7176 <= S),
    forall (m0 : word -> option byte),
    forall (ST : stk psegs m0 lo (sp - 112)),
    forall (MI : mem_inv psegs m0),
    forall (FR : rw_cells psegs m0 (sp - 112) [C8 (Z_to_bv 64 ((Z.shiftr (S + 88) 3) + 2147450880)); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (LD : rw_cells psegs m0 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]),
    forall (NX : rw_cells psegs m0 (S + 160) [C8 (Z_to_bv 64 nx)]),
    forall (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (C88 : rw_cells psegs m0 (C + 88) [CB 8 j88]),
    forall (CLD : rw_cells psegs m0 (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))]),
    forall (C160 : rw_cells psegs m0 (C + 160) [CB 8 j160]),
    forall (SZC : u8ro psegs m0 SVC (repeat (Z_to_bv 8 0) 897)),
    forall (D56 : rw_cells psegs m0 (pd + 56) [CB 8 j56]),
    forall (SZD : u8ro psegs m0 SVD (repeat (Z_to_bv 8 0) 14)),
    forall (LCR : 0 <= lc < 2 ^ 64),
    forall (DCR : 0 <= dc < 2 ^ 64),
    forall (NXR : S + 1384 <= nx <= S + 1384 + 5776),
    forall (WPR : 0 <= W' < 2 ^ 64),
    forall (K0 : W' = 0 -> forall m' : word -> option byte, munch ([(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp -> rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] -> rw_cells psegs m' (C + 88) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))] -> rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 C)] -> forall y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word, Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (KW : W' <> 0 -> forall (m' : word -> option byte) (a3 a4 a5 a6 : word), munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp - 112) -> rw_cells psegs m' (sp - 112) [C8 (Z_to_bv 64 (shadow_of (S + 88))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] -> rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] -> rw_cells psegs m' (C + 88) [CB 8 j88] -> rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))] -> rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [CB 8 j56] -> shz0 psegs m' S 7176 -> shz0 psegs m' C 7176 -> shz0 psegs m' pd 112 -> evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (AddrAU.f_inflateCopy + 1076)) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 C) (Z_to_bv 64 pd) (Z_to_bv 64 W') (Z_to_bv 64 W) (Z_to_bv 64 whave) a3 a4 a5 a6 y17 (Z_to_bv 64 S) (Z_to_bv 64 (S + 88)) (Z_to_bv 64 W') y21 y22 (Z_to_bv 64 SHB) y24 y25 y26 y27 y28 y29 y30 y31) F (Z_to_bv 64 AddrAU.f___asan_memcpy) fc None m' (seg_rom psegs))),
    forall (LO0 : 0 <= lo),
    forall (SR : 0 < S /\ S + 7176 <= 2 ^ 47),
    forall (CRR : 0 < C /\ C + 7176 <= 2 ^ 47),
    forall (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (SVCB : 2147450880 <= SVC /\ SVC + 897 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (SVDB : 2147450880 <= SVD /\ SVD + 14 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (ESVC : id (SVC = (Z.shiftr C 3) + 2147450880)),
    forall (ESVD : id (SVD = (Z.shiftr pd 3) + 2147450880)),
    forall (W0 : W' = 0),
    forall (MU : munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168); (C + 88, C + 96); (pd + 56, pd + 64)] m m0),
    forall (WM : wmono psegs m m0),
    forall (RD : ov_read_bytes psegs m (wa (SVC + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (C0 : rw_cells psegs m0 C [C8 (Z_to_bv 64 pd)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 15)) 1 = Some [Z_to_bv 8 0]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some y15) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some (Z_to_bv 64 (S + 88))) TEmpty) (Some (Z_to_bv 64 lc)) (TNode TEmpty (Some y27) TEmpty))) (Some y1) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some y25) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some y21) TEmpty) (Some (Z_to_bv 64 (S + 1384))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some y16) TEmpty) (Some (Z_to_bv 64 C)) (TNode TEmpty (Some y24) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 W')) TEmpty) (Some (Z_to_bv 64 (C + 1384))) (TNode TEmpty (Some y28) TEmpty))) (Some (Z_to_bv 64 (sp - 112))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some y26) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some y22) TEmpty) (Some y14) (TNode TEmpty (Some y30) TEmpty))))) F (Z_to_bv 64 (addr! (AddrAU.f_inflateCopy + 0x3b4))) fc None m0 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 MU WM RD C0 RD0.
  (* next (+ 0x3b4): add a1,s2,160 ; srl ; add ; lbu shadow(S + 160) ; bnez ; ld a1 = next ; sub a3,a1,a3 ;
     srl a1,a3,2 ; li a4,1444 ; bltu a4,a1 -> unimp ; not a1,a2 ; bltu a1,a3 -> unimp ; add a1,s0,160 ; srl ; add ;
     lbu shadow(C + 160) ; bnez ; add a2,a2,a3 ; sd -> copy->next *)
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVS SVS S (S + 160) 20. all: sh_rd SZS 20. all: zstep. all: zstep.
  all: if_false.
  all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
  all: first [ trap_f KO9 | (rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; trap_f KO9) ].
  all: zstep. all: zstep.
  all: rewrite (lxor_ones64 (C + 1384)) by lia. all: unfold bv_ltu. all: rewrite ?unsigned_lit by lia. all: trap_f KO10.
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVC SVC C (C + 160) 20. all: sh_rd SZC 20. all: zstep. all: zstep.
  all: if_false.
  all: zstep.
  all: hideF PDM. all: hideF PDA. all: hideF SPD. all: hideF SM. all: zstep. all: unfold boxF in PDM, PDA, SPD, SM.
  all: replace (C + 1384 + (nx - (S + 1384))) with (C + (nx - S)) in C160 by lia.
  (* + 0x400: beqz s4 *)
  all: zstep.
  all: lazymatch goal with
       | H : _ <> 0 |- _ => brF_f KW0; clear KW0; pose proof (I : icf2_win) as WIN0
       | _ => brF_t KW0; clear KW0; lazymatch type of W0 with ?w = 0 => subst w end; pose proof (I : icf2_now) as NOW0
       end.
  (* a window (+ 0x404),      one step per sentence (WIN0): ld a0 = the slot (the shadow address of S + 88) ; lbu its
     byte ; bnez ; add a0,s2,76 ; srl ; add ; lb shadow(S + 76) ; ld a1 = state->window (via s3) ; bnez a2 ;
     lwu a2 = whave ; mv a0,s4 ; jal __asan_memcpy (ra + 0x434) *)
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_atx ESVS SVS S (S + 88) 11) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_rd SZS 11) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (sh_atx ESVS SVS S (S + 76) 9) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_rd SZS 9) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (rewrite ?(sxb_small 0) by lia) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  (* no window (+ 0x438),      one step per sentence (NOW0): add a2,s0,88 ; srl a1 ; add a1 ; lbu shadow(C + 88) ;
     bnez ; sd s4 -> copy->window ; add a0,a0,56 ; srl ; add ; lbu shadow(pd + 56) ; beqz (taken, + 0x244) ;
     sd s0 -> dest->state ; j ; mv a0,a1 (the shadow byte, 0) and the epilogue (ic_ret written out) *)
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (sh_atx ESVC SVC C (C + 88) 11) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (sh_rd SZC 11) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (if_false) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (sh_atx ESVD SVD pd (pd + 56) 7) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (sh_rd SZD 7) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (if_true) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (hideF SM; hideF CM; hideF SC; zstep; unfold boxF in SM, CM, SC) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (release_frame FR ST sp) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (replace (sp - 112 + 112) with sp by lia) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (eapply K0; [reflexivity | exact MU | exact WM | exact MI | exact ST | exact C0 | exact C88
                              | exact CLD | exact C160 | exact D56]) | _ => idtac end.
  all: try clear WIN0.
  (* the window's memcpy: a2 = whave *)
  all: replace (zx32 (Z_to_bv 64 whave)) with (Z_to_bv 64 whave)
         by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  all: replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         let SZS1 := fresh "SZS1" in let SZC1 := fresh "SZC1" in let SZD1 := fresh "SZD1" in
         assert (SZS1 : shz0 psegs mm S 7176)
           by (unfold shz0; rewrite (nshz_al S 7176) by (clear - S0 S8; first [exact S8| reflexivity| lia]);
               change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
         assert (SZC1 : shz0 psegs mm C 7176)
           by (unfold shz0; rewrite (nshz_al C 7176) by (clear - CC0 CC8; first [exact CC8| reflexivity| lia]);
               change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVC; rewrite <- ESVC; exact SZC);
         assert (SZD1 : shz0 psegs mm pd 112)
           by (unfold shz0; rewrite (nshz_al pd 112) by (clear - PD0 PD8; first [exact PD8| reflexivity| lia]);
               change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVD; rewrite <- ESVD; exact SZD);
         eapply KW; [ assumption | exact MU | exact WM | exact MI | exact ST | exact FR | exact C0 | exact C88
                    | exact CLD | exact C160 | exact D56 | exact SZS1 | exact SZC1 | exact SZD1 ]
       end.
  Qed.

  (**                (AU speed edition): a Qed cut of the theorem below, its goal 2 of 6 at the cut line; the
      statement is the proof state there (printed by a       build), its proof the original tactics *)
  Lemma aicA_mc2_t2 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' whave lc dc nx : Z),
    forall (Q : machine_state -> Prop),
    forall (m : word -> option byte),
    forall (j0 j88 j160 j56 : list byte),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= sp - 112 - 4096),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : 0 <= pd /\ pd + 112 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= pd /\ pd + 112 <= 2 ^ 47),
    forall (PDA : pd + 112 <= lo \/ sp <= pd),
    forall (PDI : AddrAU.img_hi <= pd),
    forall (LI : AddrAU.img_hi <= lo),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPD : rng RNG pd 112),
    forall (SVD : Z),
    forall (RPDS : rng RNG SVD 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= S /\ S + 7176 <= 2 ^ 47),
    forall (SI : AddrAU.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPD : pd + 112 <= S \/ S + 7176 <= pd),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : 0 <= C /\ C + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= C /\ C + 7176 <= 2 ^ 47),
    forall (CI : AddrAU.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPD : pd + 112 <= C \/ C + 7176 <= pd),
    forall (RC : rng RNG C 7176),
    forall (SVC : Z),
    forall (RCS : rng RNG SVC 897),
    forall (SC : S + 7176 <= C \/ C + 7176 <= S),
    forall (m0 : word -> option byte),
    forall (ST : stk psegs m0 lo (sp - 112)),
    forall (MI : mem_inv psegs m0),
    forall (FR : rw_cells psegs m0 (sp - 112) [C8 (Z_to_bv 64 ((Z.shiftr (S + 88) 3) + 2147450880)); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (LD : rw_cells psegs m0 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]),
    forall (NX : rw_cells psegs m0 (S + 160) [C8 (Z_to_bv 64 nx)]),
    forall (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (C88 : rw_cells psegs m0 (C + 88) [CB 8 j88]),
    forall (CLD : rw_cells psegs m0 (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))]),
    forall (C160 : rw_cells psegs m0 (C + 160) [CB 8 j160]),
    forall (SZC : u8ro psegs m0 SVC (repeat (Z_to_bv 8 0) 897)),
    forall (D56 : rw_cells psegs m0 (pd + 56) [CB 8 j56]),
    forall (SZD : u8ro psegs m0 SVD (repeat (Z_to_bv 8 0) 14)),
    forall (LCR : 0 <= lc < 2 ^ 64),
    forall (DCR : 0 <= dc < 2 ^ 64),
    forall (NXR : S + 1384 <= nx <= S + 1384 + 5776),
    forall (WPR : 0 <= W' < 2 ^ 64),
    forall (K0 : W' = 0 -> forall m' : word -> option byte, munch ([(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp -> rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] -> rw_cells psegs m' (C + 88) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))] -> rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 C)] -> forall y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word, Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (KW : W' <> 0 -> forall (m' : word -> option byte) (a3 a4 a5 a6 : word), munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp - 112) -> rw_cells psegs m' (sp - 112) [C8 (Z_to_bv 64 (shadow_of (S + 88))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] -> rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] -> rw_cells psegs m' (C + 88) [CB 8 j88] -> rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))] -> rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [CB 8 j56] -> shz0 psegs m' S 7176 -> shz0 psegs m' C 7176 -> shz0 psegs m' pd 112 -> evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (AddrAU.f_inflateCopy + 1076)) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 C) (Z_to_bv 64 pd) (Z_to_bv 64 W') (Z_to_bv 64 W) (Z_to_bv 64 whave) a3 a4 a5 a6 y17 (Z_to_bv 64 S) (Z_to_bv 64 (S + 88)) (Z_to_bv 64 W') y21 y22 (Z_to_bv 64 SHB) y24 y25 y26 y27 y28 y29 y30 y31) F (Z_to_bv 64 AddrAU.f___asan_memcpy) fc None m' (seg_rom psegs))),
    forall (LO0 : 0 <= lo),
    forall (SR : 0 < S /\ S + 7176 <= 2 ^ 47),
    forall (CRR : 0 < C /\ C + 7176 <= 2 ^ 47),
    forall (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (SVCB : 2147450880 <= SVC /\ SVC + 897 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (SVDB : 2147450880 <= SVD /\ SVD + 14 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (ESVC : id (SVC = (Z.shiftr C 3) + 2147450880)),
    forall (ESVD : id (SVD = (Z.shiftr pd 3) + 2147450880)),
    forall (W0 : W' = 0),
    forall (MU : munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168); (C + 88, C + 96); (pd + 56, pd + 64)] m m0),
    forall (WM : wmono psegs m m0),
    forall (RD : ov_read_bytes psegs m (wa (SVC + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (C0 : rw_cells psegs m0 C [C8 (Z_to_bv 64 pd)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 15)) 1 = Some [Z_to_bv 8 0]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some (Z_to_bv 64 3)) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some (Z_to_bv 64 (S + 88))) TEmpty) (Some (Z_to_bv 64 lc)) (TNode TEmpty (Some y27) TEmpty))) (Some y1) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some y25) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some y21) TEmpty) (Some (Z_to_bv 64 (S + 1384))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some y16) TEmpty) (Some (Z_to_bv 64 C)) (TNode TEmpty (Some y24) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 W')) TEmpty) (Some (Z_to_bv 64 (C + 1384))) (TNode TEmpty (Some y28) TEmpty))) (Some (Z_to_bv 64 (sp - 112))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some y26) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some y22) TEmpty) (Some (Z_to_bv 64 (S + 7156))) (TNode TEmpty (Some y30) TEmpty))))) F (Z_to_bv 64 (addr! (AddrAU.f_inflateCopy + 0x3b4))) fc None m0 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 MU WM RD C0 RD0.
  (* next (+ 0x3b4): add a1,s2,160 ; srl ; add ; lbu shadow(S + 160) ; bnez ; ld a1 = next ; sub a3,a1,a3 ;
     srl a1,a3,2 ; li a4,1444 ; bltu a4,a1 -> unimp ; not a1,a2 ; bltu a1,a3 -> unimp ; add a1,s0,160 ; srl ; add ;
     lbu shadow(C + 160) ; bnez ; add a2,a2,a3 ; sd -> copy->next *)
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVS SVS S (S + 160) 20. all: sh_rd SZS 20. all: zstep. all: zstep.
  all: if_false.
  all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
  all: first [ trap_f KO9 | (rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; trap_f KO9) ].
  all: zstep. all: zstep.
  all: rewrite (lxor_ones64 (C + 1384)) by lia. all: unfold bv_ltu. all: rewrite ?unsigned_lit by lia. all: trap_f KO10.
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVC SVC C (C + 160) 20. all: sh_rd SZC 20. all: zstep. all: zstep.
  all: if_false.
  all: zstep.
  all: hideF PDM. all: hideF PDA. all: hideF SPD. all: hideF SM. all: zstep. all: unfold boxF in PDM, PDA, SPD, SM.
  all: replace (C + 1384 + (nx - (S + 1384))) with (C + (nx - S)) in C160 by lia.
  (* + 0x400: beqz s4 *)
  all: zstep.
  all: lazymatch goal with
       | H : _ <> 0 |- _ => brF_f KW0; clear KW0; pose proof (I : icf2_win) as WIN0
       | _ => brF_t KW0; clear KW0; lazymatch type of W0 with ?w = 0 => subst w end; pose proof (I : icf2_now) as NOW0
       end.
  (* a window (+ 0x404),      one step per sentence (WIN0): ld a0 = the slot (the shadow address of S + 88) ; lbu its
     byte ; bnez ; add a0,s2,76 ; srl ; add ; lb shadow(S + 76) ; ld a1 = state->window (via s3) ; bnez a2 ;
     lwu a2 = whave ; mv a0,s4 ; jal __asan_memcpy (ra + 0x434) *)
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_atx ESVS SVS S (S + 88) 11) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_rd SZS 11) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (sh_atx ESVS SVS S (S + 76) 9) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_rd SZS 9) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (rewrite ?(sxb_small 0) by lia) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  (* no window (+ 0x438),      one step per sentence (NOW0): add a2,s0,88 ; srl a1 ; add a1 ; lbu shadow(C + 88) ;
     bnez ; sd s4 -> copy->window ; add a0,a0,56 ; srl ; add ; lbu shadow(pd + 56) ; beqz (taken, + 0x244) ;
     sd s0 -> dest->state ; j ; mv a0,a1 (the shadow byte, 0) and the epilogue (ic_ret written out) *)
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (sh_atx ESVC SVC C (C + 88) 11) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (sh_rd SZC 11) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (if_false) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (sh_atx ESVD SVD pd (pd + 56) 7) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (sh_rd SZD 7) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (if_true) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (hideF SM; hideF CM; hideF SC; zstep; unfold boxF in SM, CM, SC) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (release_frame FR ST sp) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (replace (sp - 112 + 112) with sp by lia) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (eapply K0; [reflexivity | exact MU | exact WM | exact MI | exact ST | exact C0 | exact C88
                              | exact CLD | exact C160 | exact D56]) | _ => idtac end.
  all: try clear WIN0.
  (* the window's memcpy: a2 = whave *)
  all: replace (zx32 (Z_to_bv 64 whave)) with (Z_to_bv 64 whave)
         by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  all: replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         let SZS1 := fresh "SZS1" in let SZC1 := fresh "SZC1" in let SZD1 := fresh "SZD1" in
         assert (SZS1 : shz0 psegs mm S 7176)
           by (unfold shz0; rewrite (nshz_al S 7176) by (clear - S0 S8; first [exact S8| reflexivity| lia]);
               change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
         assert (SZC1 : shz0 psegs mm C 7176)
           by (unfold shz0; rewrite (nshz_al C 7176) by (clear - CC0 CC8; first [exact CC8| reflexivity| lia]);
               change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVC; rewrite <- ESVC; exact SZC);
         assert (SZD1 : shz0 psegs mm pd 112)
           by (unfold shz0; rewrite (nshz_al pd 112) by (clear - PD0 PD8; first [exact PD8| reflexivity| lia]);
               change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVD; rewrite <- ESVD; exact SZD);
         eapply KW; [ assumption | exact MU | exact WM | exact MI | exact ST | exact FR | exact C0 | exact C88
                    | exact CLD | exact C160 | exact D56 | exact SZS1 | exact SZC1 | exact SZD1 ]
       end.
  Qed.

  (**                (AU speed edition): a Qed cut of the theorem below, its goal 3 of 6 at the cut line; the
      statement is the proof state there (printed by a       build), its proof the original tactics *)
  Lemma aicA_mc2_t3 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' whave lc dc nx : Z),
    forall (Q : machine_state -> Prop),
    forall (m : word -> option byte),
    forall (j0 j88 j160 j56 : list byte),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= sp - 112 - 4096),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : 0 <= pd /\ pd + 112 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= pd /\ pd + 112 <= 2 ^ 47),
    forall (PDA : pd + 112 <= lo \/ sp <= pd),
    forall (PDI : AddrAU.img_hi <= pd),
    forall (LI : AddrAU.img_hi <= lo),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPD : rng RNG pd 112),
    forall (SVD : Z),
    forall (RPDS : rng RNG SVD 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= S /\ S + 7176 <= 2 ^ 47),
    forall (SI : AddrAU.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPD : pd + 112 <= S \/ S + 7176 <= pd),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : 0 <= C /\ C + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= C /\ C + 7176 <= 2 ^ 47),
    forall (CI : AddrAU.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPD : pd + 112 <= C \/ C + 7176 <= pd),
    forall (RC : rng RNG C 7176),
    forall (SVC : Z),
    forall (RCS : rng RNG SVC 897),
    forall (SC : S + 7176 <= C \/ C + 7176 <= S),
    forall (m0 m1 m2 : word -> option byte),
    forall (ST : stk psegs m2 lo (sp - 112)),
    forall (MI : mem_inv psegs m2),
    forall (FR : rw_cells psegs m2 (sp - 112) [C8 (Z_to_bv 64 ((Z.shiftr (S + 88) 3) + 2147450880)); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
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
    forall (K0 : W' = 0 -> forall m' : word -> option byte, munch ([(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp -> rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] -> rw_cells psegs m' (C + 88) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))] -> rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 C)] -> forall y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word, Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (KW : W' <> 0 -> forall (m' : word -> option byte) (a3 a4 a5 a6 : word), munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp - 112) -> rw_cells psegs m' (sp - 112) [C8 (Z_to_bv 64 (shadow_of (S + 88))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] -> rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] -> rw_cells psegs m' (C + 88) [CB 8 j88] -> rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))] -> rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [CB 8 j56] -> shz0 psegs m' S 7176 -> shz0 psegs m' C 7176 -> shz0 psegs m' pd 112 -> evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (AddrAU.f_inflateCopy + 1076)) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 C) (Z_to_bv 64 pd) (Z_to_bv 64 W') (Z_to_bv 64 W) (Z_to_bv 64 whave) a3 a4 a5 a6 y17 (Z_to_bv 64 S) (Z_to_bv 64 (S + 88)) (Z_to_bv 64 W') y21 y22 (Z_to_bv 64 SHB) y24 y25 y26 y27 y28 y29 y30 y31) F (Z_to_bv 64 AddrAU.f___asan_memcpy) fc None m' (seg_rom psegs))),
    forall (LO0 : 0 <= lo),
    forall (SR : 0 < S /\ S + 7176 <= 2 ^ 47),
    forall (CRR : 0 < C /\ C + 7176 <= 2 ^ 47),
    forall (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (SVCB : 2147450880 <= SVC /\ SVC + 897 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (SVDB : 2147450880 <= SVD /\ SVD + 14 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (ESVC : id (SVC = (Z.shiftr C 3) + 2147450880)),
    forall (ESVD : id (SVD = (Z.shiftr pd 3) + 2147450880)),
    forall (W0 : W' = 0),
    forall (MU : munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168); (C + 88, C + 96); (pd + 56, pd + 64)] m m2),
    forall (WM : wmono psegs m m2),
    forall (RD : ov_read_bytes psegs m (wa (SVC + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (C0 : rw_cells psegs m2 C [C8 (Z_to_bv 64 pd)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 15)) 1 = Some [Z_to_bv 8 0]),
    forall (RD1 : ov_read_bytes psegs m0 (wa (SVC + 15)) 1 = Some [Z_to_bv 8 0]),
    forall (RD2 : ov_read_bytes psegs m1 (wa (SVS + 16)) 1 = Some [Z_to_bv 8 0]),
    forall (RD3 : ov_read_bytes psegs m1 (wa (SVC + 16)) 1 = Some [Z_to_bv 8 0]),
    forall (CLD : rw_cells psegs m2 (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some (Z_to_bv 64 (C + 1384 + (dc - (S + 1384))))) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some (Z_to_bv 64 (S + 88))) TEmpty) (Some (Z_to_bv 64 (C + 128))) (TNode TEmpty (Some y27) TEmpty))) (Some y1) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some y25) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some y21) TEmpty) (Some (Z_to_bv 64 (S + 1384))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 1444)) TEmpty) (Some (Z_to_bv 64 C)) (TNode TEmpty (Some y24) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 W')) TEmpty) (Some (Z_to_bv 64 (C + 1384))) (TNode TEmpty (Some y28) TEmpty))) (Some (Z_to_bv 64 (sp - 112))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some y26) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some y22) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some y30) TEmpty))))) F (Z_to_bv 64 (addr! (AddrAU.f_inflateCopy + 0x3b4))) fc None m2 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 m1 m2 ST MI FR LD NX SZS C88 C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 MU WM RD C0 RD0 RD1 RD2 RD3 CLD.
  (* next (+ 0x3b4): add a1,s2,160 ; srl ; add ; lbu shadow(S + 160) ; bnez ; ld a1 = next ; sub a3,a1,a3 ;
     srl a1,a3,2 ; li a4,1444 ; bltu a4,a1 -> unimp ; not a1,a2 ; bltu a1,a3 -> unimp ; add a1,s0,160 ; srl ; add ;
     lbu shadow(C + 160) ; bnez ; add a2,a2,a3 ; sd -> copy->next *)
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVS SVS S (S + 160) 20. all: sh_rd SZS 20. all: zstep. all: zstep.
  all: if_false.
  all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
  all: first [ trap_f KO9 | (rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; trap_f KO9) ].
  all: zstep. all: zstep.
  all: rewrite (lxor_ones64 (C + 1384)) by lia. all: unfold bv_ltu. all: rewrite ?unsigned_lit by lia. all: trap_f KO10.
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVC SVC C (C + 160) 20. all: sh_rd SZC 20. all: zstep. all: zstep.
  all: if_false.
  all: zstep.
  all: hideF PDM. all: hideF PDA. all: hideF SPD. all: hideF SM. all: zstep. all: unfold boxF in PDM, PDA, SPD, SM.
  all: replace (C + 1384 + (nx - (S + 1384))) with (C + (nx - S)) in C160 by lia.
  (* + 0x400: beqz s4 *)
  all: zstep.
  all: lazymatch goal with
       | H : _ <> 0 |- _ => brF_f KW0; clear KW0; pose proof (I : icf2_win) as WIN0
       | _ => brF_t KW0; clear KW0; lazymatch type of W0 with ?w = 0 => subst w end; pose proof (I : icf2_now) as NOW0
       end.
  (* a window (+ 0x404),      one step per sentence (WIN0): ld a0 = the slot (the shadow address of S + 88) ; lbu its
     byte ; bnez ; add a0,s2,76 ; srl ; add ; lb shadow(S + 76) ; ld a1 = state->window (via s3) ; bnez a2 ;
     lwu a2 = whave ; mv a0,s4 ; jal __asan_memcpy (ra + 0x434) *)
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_atx ESVS SVS S (S + 88) 11) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_rd SZS 11) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (sh_atx ESVS SVS S (S + 76) 9) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_rd SZS 9) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (rewrite ?(sxb_small 0) by lia) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  (* no window (+ 0x438),      one step per sentence (NOW0): add a2,s0,88 ; srl a1 ; add a1 ; lbu shadow(C + 88) ;
     bnez ; sd s4 -> copy->window ; add a0,a0,56 ; srl ; add ; lbu shadow(pd + 56) ; beqz (taken, + 0x244) ;
     sd s0 -> dest->state ; j ; mv a0,a1 (the shadow byte, 0) and the epilogue (ic_ret written out) *)
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (sh_atx ESVC SVC C (C + 88) 11) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (sh_rd SZC 11) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (if_false) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (sh_atx ESVD SVD pd (pd + 56) 7) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (sh_rd SZD 7) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (if_true) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (hideF SM; hideF CM; hideF SC; zstep; unfold boxF in SM, CM, SC) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (release_frame FR ST sp) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (replace (sp - 112 + 112) with sp by lia) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (eapply K0; [reflexivity | exact MU | exact WM | exact MI | exact ST | exact C0 | exact C88
                              | exact CLD | exact C160 | exact D56]) | _ => idtac end.
  all: try clear WIN0.
  (* the window's memcpy: a2 = whave *)
  all: replace (zx32 (Z_to_bv 64 whave)) with (Z_to_bv 64 whave)
         by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  all: replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         let SZS1 := fresh "SZS1" in let SZC1 := fresh "SZC1" in let SZD1 := fresh "SZD1" in
         assert (SZS1 : shz0 psegs mm S 7176)
           by (unfold shz0; rewrite (nshz_al S 7176) by (clear - S0 S8; first [exact S8| reflexivity| lia]);
               change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
         assert (SZC1 : shz0 psegs mm C 7176)
           by (unfold shz0; rewrite (nshz_al C 7176) by (clear - CC0 CC8; first [exact CC8| reflexivity| lia]);
               change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVC; rewrite <- ESVC; exact SZC);
         assert (SZD1 : shz0 psegs mm pd 112)
           by (unfold shz0; rewrite (nshz_al pd 112) by (clear - PD0 PD8; first [exact PD8| reflexivity| lia]);
               change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVD; rewrite <- ESVD; exact SZD);
         eapply KW; [ assumption | exact MU | exact WM | exact MI | exact ST | exact FR | exact C0 | exact C88
                    | exact CLD | exact C160 | exact D56 | exact SZS1 | exact SZC1 | exact SZD1 ]
       end.
  Qed.

  (**                (AU speed edition): a Qed cut of the theorem below, its goal 4 of 6 at the cut line; the
      statement is the proof state there (printed by a       build), its proof the original tactics *)
  Lemma aicA_mc2_t4 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' whave lc dc nx : Z),
    forall (Q : machine_state -> Prop),
    forall (m : word -> option byte),
    forall (j0 j88 j160 j56 : list byte),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= sp - 112 - 4096),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : 0 <= pd /\ pd + 112 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= pd /\ pd + 112 <= 2 ^ 47),
    forall (PDA : pd + 112 <= lo \/ sp <= pd),
    forall (PDI : AddrAU.img_hi <= pd),
    forall (LI : AddrAU.img_hi <= lo),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPD : rng RNG pd 112),
    forall (SVD : Z),
    forall (RPDS : rng RNG SVD 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= S /\ S + 7176 <= 2 ^ 47),
    forall (SI : AddrAU.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPD : pd + 112 <= S \/ S + 7176 <= pd),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : 0 <= C /\ C + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= C /\ C + 7176 <= 2 ^ 47),
    forall (CI : AddrAU.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPD : pd + 112 <= C \/ C + 7176 <= pd),
    forall (RC : rng RNG C 7176),
    forall (SVC : Z),
    forall (RCS : rng RNG SVC 897),
    forall (SC : S + 7176 <= C \/ C + 7176 <= S),
    forall (m0 : word -> option byte),
    forall (ST : stk psegs m0 lo (sp - 112)),
    forall (MI : mem_inv psegs m0),
    forall (FR : rw_cells psegs m0 (sp - 112) [C8 (Z_to_bv 64 ((Z.shiftr (S + 88) 3) + 2147450880)); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (LD : rw_cells psegs m0 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]),
    forall (NX : rw_cells psegs m0 (S + 160) [C8 (Z_to_bv 64 nx)]),
    forall (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (C88 : rw_cells psegs m0 (C + 88) [CB 8 j88]),
    forall (CLD : rw_cells psegs m0 (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))]),
    forall (C160 : rw_cells psegs m0 (C + 160) [CB 8 j160]),
    forall (SZC : u8ro psegs m0 SVC (repeat (Z_to_bv 8 0) 897)),
    forall (D56 : rw_cells psegs m0 (pd + 56) [CB 8 j56]),
    forall (SZD : u8ro psegs m0 SVD (repeat (Z_to_bv 8 0) 14)),
    forall (LCR : 0 <= lc < 2 ^ 64),
    forall (DCR : 0 <= dc < 2 ^ 64),
    forall (NXR : S + 1384 <= nx <= S + 1384 + 5776),
    forall (WPR : 0 <= W' < 2 ^ 64),
    forall (K0 : W' = 0 -> forall m' : word -> option byte, munch ([(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp -> rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] -> rw_cells psegs m' (C + 88) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))] -> rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 C)] -> forall y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word, Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (KW : W' <> 0 -> forall (m' : word -> option byte) (a3 a4 a5 a6 : word), munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp - 112) -> rw_cells psegs m' (sp - 112) [C8 (Z_to_bv 64 (shadow_of (S + 88))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] -> rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] -> rw_cells psegs m' (C + 88) [CB 8 j88] -> rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))] -> rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [CB 8 j56] -> shz0 psegs m' S 7176 -> shz0 psegs m' C 7176 -> shz0 psegs m' pd 112 -> evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (AddrAU.f_inflateCopy + 1076)) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 C) (Z_to_bv 64 pd) (Z_to_bv 64 W') (Z_to_bv 64 W) (Z_to_bv 64 whave) a3 a4 a5 a6 y17 (Z_to_bv 64 S) (Z_to_bv 64 (S + 88)) (Z_to_bv 64 W') y21 y22 (Z_to_bv 64 SHB) y24 y25 y26 y27 y28 y29 y30 y31) F (Z_to_bv 64 AddrAU.f___asan_memcpy) fc None m' (seg_rom psegs))),
    forall (LO0 : 0 <= lo),
    forall (SR : 0 < S /\ S + 7176 <= 2 ^ 47),
    forall (CRR : 0 < C /\ C + 7176 <= 2 ^ 47),
    forall (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (SVCB : 2147450880 <= SVC /\ SVC + 897 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (SVDB : 2147450880 <= SVD /\ SVD + 14 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (ESVC : id (SVC = (Z.shiftr C 3) + 2147450880)),
    forall (ESVD : id (SVD = (Z.shiftr pd 3) + 2147450880)),
    forall (W0 : W' <> 0),
    forall (WHC : rw_cells psegs m0 (S + 76) [C4 (Z_to_bv 64 whave)]),
    forall (W88 : rw_cells psegs m0 (S + 88) [C8 (Z_to_bv 64 W)]),
    forall (WHR : 0 <= whave < 2 ^ 32),
    forall (MU : munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m0),
    forall (WM : wmono psegs m m0),
    forall (RD : ov_read_bytes psegs m (wa (SVC + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (C0 : rw_cells psegs m0 C [C8 (Z_to_bv 64 pd)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 15)) 1 = Some [Z_to_bv 8 0]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some (Z_to_bv 64 3)) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some (Z_to_bv 64 (S + 88))) TEmpty) (Some (Z_to_bv 64 lc)) (TNode TEmpty (Some y27) TEmpty))) (Some y1) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some y25) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some y21) TEmpty) (Some (Z_to_bv 64 (S + 1384))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some y16) TEmpty) (Some (Z_to_bv 64 C)) (TNode TEmpty (Some y24) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 W')) TEmpty) (Some (Z_to_bv 64 (C + 1384))) (TNode TEmpty (Some y28) TEmpty))) (Some (Z_to_bv 64 (sp - 112))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some y26) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some y22) TEmpty) (Some (Z_to_bv 64 (S + 7156))) (TNode TEmpty (Some y30) TEmpty))))) F (Z_to_bv 64 (addr! (AddrAU.f_inflateCopy + 0x3b4))) fc None m0 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 WHC W88 WHR MU WM RD C0 RD0.
  (* next (+ 0x3b4): add a1,s2,160 ; srl ; add ; lbu shadow(S + 160) ; bnez ; ld a1 = next ; sub a3,a1,a3 ;
     srl a1,a3,2 ; li a4,1444 ; bltu a4,a1 -> unimp ; not a1,a2 ; bltu a1,a3 -> unimp ; add a1,s0,160 ; srl ; add ;
     lbu shadow(C + 160) ; bnez ; add a2,a2,a3 ; sd -> copy->next *)
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVS SVS S (S + 160) 20. all: sh_rd SZS 20. all: zstep. all: zstep.
  all: if_false.
  all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
  all: first [ trap_f KO9 | (rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; trap_f KO9) ].
  all: zstep. all: zstep.
  all: rewrite (lxor_ones64 (C + 1384)) by lia. all: unfold bv_ltu. all: rewrite ?unsigned_lit by lia. all: trap_f KO10.
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVC SVC C (C + 160) 20. all: sh_rd SZC 20. all: zstep. all: zstep.
  all: if_false.
  all: zstep.
  all: hideF PDM. all: hideF PDA. all: hideF SPD. all: hideF SM. all: zstep. all: unfold boxF in PDM, PDA, SPD, SM.
  all: replace (C + 1384 + (nx - (S + 1384))) with (C + (nx - S)) in C160 by lia.
  (* + 0x400: beqz s4 *)
  all: zstep.
  all: lazymatch goal with
       | H : _ <> 0 |- _ => brF_f KW0; clear KW0; pose proof (I : icf2_win) as WIN0
       | _ => brF_t KW0; clear KW0; lazymatch type of W0 with ?w = 0 => subst w end; pose proof (I : icf2_now) as NOW0
       end.
  (* a window (+ 0x404),      one step per sentence (WIN0): ld a0 = the slot (the shadow address of S + 88) ; lbu its
     byte ; bnez ; add a0,s2,76 ; srl ; add ; lb shadow(S + 76) ; ld a1 = state->window (via s3) ; bnez a2 ;
     lwu a2 = whave ; mv a0,s4 ; jal __asan_memcpy (ra + 0x434) *)
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_atx ESVS SVS S (S + 88) 11) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_rd SZS 11) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (sh_atx ESVS SVS S (S + 76) 9) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_rd SZS 9) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (rewrite ?(sxb_small 0) by lia) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  (* no window (+ 0x438),      one step per sentence (NOW0): add a2,s0,88 ; srl a1 ; add a1 ; lbu shadow(C + 88) ;
     bnez ; sd s4 -> copy->window ; add a0,a0,56 ; srl ; add ; lbu shadow(pd + 56) ; beqz (taken, + 0x244) ;
     sd s0 -> dest->state ; j ; mv a0,a1 (the shadow byte, 0) and the epilogue (ic_ret written out) *)
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (sh_atx ESVC SVC C (C + 88) 11) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (sh_rd SZC 11) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (if_false) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (sh_atx ESVD SVD pd (pd + 56) 7) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (sh_rd SZD 7) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (if_true) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (hideF SM; hideF CM; hideF SC; zstep; unfold boxF in SM, CM, SC) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (release_frame FR ST sp) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (replace (sp - 112 + 112) with sp by lia) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (eapply K0; [reflexivity | exact MU | exact WM | exact MI | exact ST | exact C0 | exact C88
                              | exact CLD | exact C160 | exact D56]) | _ => idtac end.
  all: try clear WIN0.
  (* the window's memcpy: a2 = whave *)
  all: replace (zx32 (Z_to_bv 64 whave)) with (Z_to_bv 64 whave)
         by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  all: replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         let SZS1 := fresh "SZS1" in let SZC1 := fresh "SZC1" in let SZD1 := fresh "SZD1" in
         assert (SZS1 : shz0 psegs mm S 7176)
           by (unfold shz0; rewrite (nshz_al S 7176) by (clear - S0 S8; first [exact S8| reflexivity| lia]);
               change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
         assert (SZC1 : shz0 psegs mm C 7176)
           by (unfold shz0; rewrite (nshz_al C 7176) by (clear - CC0 CC8; first [exact CC8| reflexivity| lia]);
               change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVC; rewrite <- ESVC; exact SZC);
         assert (SZD1 : shz0 psegs mm pd 112)
           by (unfold shz0; rewrite (nshz_al pd 112) by (clear - PD0 PD8; first [exact PD8| reflexivity| lia]);
               change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVD; rewrite <- ESVD; exact SZD);
         eapply KW; [ assumption | exact MU | exact WM | exact MI | exact ST | exact FR | exact C0 | exact C88
                    | exact CLD | exact C160 | exact D56 | exact SZS1 | exact SZC1 | exact SZD1 ]
       end.
  Qed.

  (**                (AU speed edition): a Qed cut of the theorem below, its goal 5 of 6 at the cut line; the
      statement is the proof state there (printed by a       build), its proof the original tactics *)
  Lemma aicA_mc2_t5 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' whave lc dc nx : Z),
    forall (Q : machine_state -> Prop),
    forall (m : word -> option byte),
    forall (j0 j88 j160 j56 : list byte),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= sp - 112 - 4096),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : 0 <= pd /\ pd + 112 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= pd /\ pd + 112 <= 2 ^ 47),
    forall (PDA : pd + 112 <= lo \/ sp <= pd),
    forall (PDI : AddrAU.img_hi <= pd),
    forall (LI : AddrAU.img_hi <= lo),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPD : rng RNG pd 112),
    forall (SVD : Z),
    forall (RPDS : rng RNG SVD 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= S /\ S + 7176 <= 2 ^ 47),
    forall (SI : AddrAU.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPD : pd + 112 <= S \/ S + 7176 <= pd),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : 0 <= C /\ C + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= C /\ C + 7176 <= 2 ^ 47),
    forall (CI : AddrAU.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPD : pd + 112 <= C \/ C + 7176 <= pd),
    forall (RC : rng RNG C 7176),
    forall (SVC : Z),
    forall (RCS : rng RNG SVC 897),
    forall (SC : S + 7176 <= C \/ C + 7176 <= S),
    forall (m0 m1 m2 : word -> option byte),
    forall (ST : stk psegs m2 lo (sp - 112)),
    forall (MI : mem_inv psegs m2),
    forall (FR : rw_cells psegs m2 (sp - 112) [C8 (Z_to_bv 64 ((Z.shiftr (S + 88) 3) + 2147450880)); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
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
    forall (K0 : W' = 0 -> forall m' : word -> option byte, munch ([(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp -> rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] -> rw_cells psegs m' (C + 88) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))] -> rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 C)] -> forall y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word, Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (KW : W' <> 0 -> forall (m' : word -> option byte) (a3 a4 a5 a6 : word), munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp - 112) -> rw_cells psegs m' (sp - 112) [C8 (Z_to_bv 64 (shadow_of (S + 88))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] -> rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] -> rw_cells psegs m' (C + 88) [CB 8 j88] -> rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))] -> rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [CB 8 j56] -> shz0 psegs m' S 7176 -> shz0 psegs m' C 7176 -> shz0 psegs m' pd 112 -> evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (AddrAU.f_inflateCopy + 1076)) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 C) (Z_to_bv 64 pd) (Z_to_bv 64 W') (Z_to_bv 64 W) (Z_to_bv 64 whave) a3 a4 a5 a6 y17 (Z_to_bv 64 S) (Z_to_bv 64 (S + 88)) (Z_to_bv 64 W') y21 y22 (Z_to_bv 64 SHB) y24 y25 y26 y27 y28 y29 y30 y31) F (Z_to_bv 64 AddrAU.f___asan_memcpy) fc None m' (seg_rom psegs))),
    forall (LO0 : 0 <= lo),
    forall (SR : 0 < S /\ S + 7176 <= 2 ^ 47),
    forall (CRR : 0 < C /\ C + 7176 <= 2 ^ 47),
    forall (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (SVCB : 2147450880 <= SVC /\ SVC + 897 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (SVDB : 2147450880 <= SVD /\ SVD + 14 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (ESVC : id (SVC = (Z.shiftr C 3) + 2147450880)),
    forall (ESVD : id (SVD = (Z.shiftr pd 3) + 2147450880)),
    forall (W0 : W' <> 0),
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
    forall (CLD : rw_cells psegs m2 (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some (Z_to_bv 64 (C + 1384 + (dc - (S + 1384))))) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some (Z_to_bv 64 (S + 88))) TEmpty) (Some (Z_to_bv 64 (C + 128))) (TNode TEmpty (Some y27) TEmpty))) (Some y1) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some y25) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some y21) TEmpty) (Some (Z_to_bv 64 (S + 1384))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 1444)) TEmpty) (Some (Z_to_bv 64 C)) (TNode TEmpty (Some y24) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 W')) TEmpty) (Some (Z_to_bv 64 (C + 1384))) (TNode TEmpty (Some y28) TEmpty))) (Some (Z_to_bv 64 (sp - 112))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some y26) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some y22) TEmpty) (Some (Z_to_bv 64 0)) (TNode TEmpty (Some y30) TEmpty))))) F (Z_to_bv 64 (addr! (AddrAU.f_inflateCopy + 0x3b4))) fc None m2 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 m1 m2 ST MI FR LD NX SZS C88 C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 WHC W88 WHR MU WM RD C0 RD0 RD1 RD2 RD3 CLD.
  (* next (+ 0x3b4): add a1,s2,160 ; srl ; add ; lbu shadow(S + 160) ; bnez ; ld a1 = next ; sub a3,a1,a3 ;
     srl a1,a3,2 ; li a4,1444 ; bltu a4,a1 -> unimp ; not a1,a2 ; bltu a1,a3 -> unimp ; add a1,s0,160 ; srl ; add ;
     lbu shadow(C + 160) ; bnez ; add a2,a2,a3 ; sd -> copy->next *)
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVS SVS S (S + 160) 20. all: sh_rd SZS 20. all: zstep. all: zstep.
  all: if_false.
  all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
  all: first [ trap_f KO9 | (rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; trap_f KO9) ].
  all: zstep. all: zstep.
  all: rewrite (lxor_ones64 (C + 1384)) by lia. all: unfold bv_ltu. all: rewrite ?unsigned_lit by lia. all: trap_f KO10.
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVC SVC C (C + 160) 20. all: sh_rd SZC 20. all: zstep. all: zstep.
  all: if_false.
  all: zstep.
  all: hideF PDM. all: hideF PDA. all: hideF SPD. all: hideF SM. all: zstep. all: unfold boxF in PDM, PDA, SPD, SM.
  all: replace (C + 1384 + (nx - (S + 1384))) with (C + (nx - S)) in C160 by lia.
  (* + 0x400: beqz s4 *)
  all: zstep.
  all: lazymatch goal with
       | H : _ <> 0 |- _ => brF_f KW0; clear KW0; pose proof (I : icf2_win) as WIN0
       | _ => brF_t KW0; clear KW0; lazymatch type of W0 with ?w = 0 => subst w end; pose proof (I : icf2_now) as NOW0
       end.
  (* a window (+ 0x404),      one step per sentence (WIN0): ld a0 = the slot (the shadow address of S + 88) ; lbu its
     byte ; bnez ; add a0,s2,76 ; srl ; add ; lb shadow(S + 76) ; ld a1 = state->window (via s3) ; bnez a2 ;
     lwu a2 = whave ; mv a0,s4 ; jal __asan_memcpy (ra + 0x434) *)
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_atx ESVS SVS S (S + 88) 11) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_rd SZS 11) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (sh_atx ESVS SVS S (S + 76) 9) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_rd SZS 9) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (rewrite ?(sxb_small 0) by lia) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  (* no window (+ 0x438),      one step per sentence (NOW0): add a2,s0,88 ; srl a1 ; add a1 ; lbu shadow(C + 88) ;
     bnez ; sd s4 -> copy->window ; add a0,a0,56 ; srl ; add ; lbu shadow(pd + 56) ; beqz (taken, + 0x244) ;
     sd s0 -> dest->state ; j ; mv a0,a1 (the shadow byte, 0) and the epilogue (ic_ret written out) *)
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (sh_atx ESVC SVC C (C + 88) 11) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (sh_rd SZC 11) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (if_false) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (sh_atx ESVD SVD pd (pd + 56) 7) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (sh_rd SZD 7) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (if_true) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (hideF SM; hideF CM; hideF SC; zstep; unfold boxF in SM, CM, SC) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (release_frame FR ST sp) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (replace (sp - 112 + 112) with sp by lia) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (eapply K0; [reflexivity | exact MU | exact WM | exact MI | exact ST | exact C0 | exact C88
                              | exact CLD | exact C160 | exact D56]) | _ => idtac end.
  all: try clear WIN0.
  (* the window's memcpy: a2 = whave *)
  all: replace (zx32 (Z_to_bv 64 whave)) with (Z_to_bv 64 whave)
         by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  all: replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         let SZS1 := fresh "SZS1" in let SZC1 := fresh "SZC1" in let SZD1 := fresh "SZD1" in
         assert (SZS1 : shz0 psegs mm S 7176)
           by (unfold shz0; rewrite (nshz_al S 7176) by (clear - S0 S8; first [exact S8| reflexivity| lia]);
               change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
         assert (SZC1 : shz0 psegs mm C 7176)
           by (unfold shz0; rewrite (nshz_al C 7176) by (clear - CC0 CC8; first [exact CC8| reflexivity| lia]);
               change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVC; rewrite <- ESVC; exact SZC);
         assert (SZD1 : shz0 psegs mm pd 112)
           by (unfold shz0; rewrite (nshz_al pd 112) by (clear - PD0 PD8; first [exact PD8| reflexivity| lia]);
               change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVD; rewrite <- ESVD; exact SZD);
         eapply KW; [ assumption | exact MU | exact WM | exact MI | exact ST | exact FR | exact C0 | exact C88
                    | exact CLD | exact C160 | exact D56 | exact SZS1 | exact SZC1 | exact SZD1 ]
       end.
  Qed.

  (**                (AU speed edition): a Qed cut of the theorem below, its goal 6 of 6 at the cut line; the
      statement is the proof state there (printed by a       build), its proof the original tactics *)
  Lemma aicA_mc2_t6 :
    forall (RNG : footprint),
    forall (F : bvmap 5 word),
    forall (fc : bv 32),
    forall (sp lo pv pd S C W W' whave lc dc nx : Z),
    forall (Q : machine_state -> Prop),
    forall (m : word -> option byte),
    forall (j0 j88 j160 j56 : list byte),
    forall (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 : word),
    forall (LO : lo + 112 + 4096 <= sp),
    forall (SP16 : sp mod 16 = 0),
    forall (SPH : sp <= 2 ^ 47),
    forall (SPL : (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= sp - 112 - 4096),
    forall (PD0 : 0 < pd),
    forall (PD8 : pd mod 8 = 0),
    forall (PDM : 0 <= pd /\ pd + 112 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= pd /\ pd + 112 <= 2 ^ 47),
    forall (PDA : pd + 112 <= lo \/ sp <= pd),
    forall (PDI : AddrAU.img_hi <= pd),
    forall (LI : AddrAU.img_hi <= lo),
    forall (RIMG : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo)),
    forall (RSTK : rng RNG (sp - 112 - 4096) (112 + 4096)),
    forall (RPD : rng RNG pd 112),
    forall (SVD : Z),
    forall (RPDS : rng RNG SVD 14),
    forall (S0 : 0 < S),
    forall (S8 : S mod 8 = 0),
    forall (SM : 0 <= S /\ S + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= S /\ S + 7176 <= 2 ^ 47),
    forall (SI : AddrAU.img_hi <= S),
    forall (SLO : S + 7176 <= lo),
    forall (SPD : pd + 112 <= S \/ S + 7176 <= pd),
    forall (RS : rng RNG S 7176),
    forall (SVS : Z),
    forall (RSS : rng RNG SVS 897),
    forall (CC0 : 0 < C),
    forall (CC8 : C mod 8 = 0),
    forall (CM : 0 <= C /\ C + 7176 <= 2147450880 \/ (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH) <= C /\ C + 7176 <= 2 ^ 47),
    forall (CI : AddrAU.img_hi <= C),
    forall (CLO : C + 7176 <= lo),
    forall (CPD : pd + 112 <= C \/ C + 7176 <= pd),
    forall (RC : rng RNG C 7176),
    forall (SVC : Z),
    forall (RCS : rng RNG SVC 897),
    forall (SC : S + 7176 <= C \/ C + 7176 <= S),
    forall (m0 : word -> option byte),
    forall (ST : stk psegs m0 lo (sp - 112)),
    forall (MI : mem_inv psegs m0),
    forall (FR : rw_cells psegs m0 (sp - 112) [C8 (Z_to_bv 64 ((Z.shiftr (S + 88) 3) + 2147450880)); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1]),
    forall (LD : rw_cells psegs m0 (S + 120) [C8 (Z_to_bv 64 lc); C8 (Z_to_bv 64 dc)]),
    forall (NX : rw_cells psegs m0 (S + 160) [C8 (Z_to_bv 64 nx)]),
    forall (SZS : u8ro psegs m0 SVS (repeat (Z_to_bv 8 0) 897)),
    forall (C88 : rw_cells psegs m0 (C + 88) [CB 8 j88]),
    forall (CLD : rw_cells psegs m0 (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))]),
    forall (C160 : rw_cells psegs m0 (C + 160) [CB 8 j160]),
    forall (SZC : u8ro psegs m0 SVC (repeat (Z_to_bv 8 0) 897)),
    forall (D56 : rw_cells psegs m0 (pd + 56) [CB 8 j56]),
    forall (SZD : u8ro psegs m0 SVD (repeat (Z_to_bv 8 0) 14)),
    forall (LCR : 0 <= lc < 2 ^ 64),
    forall (DCR : 0 <= dc < 2 ^ 64),
    forall (NXR : S + 1384 <= nx <= S + 1384 + 5776),
    forall (WPR : 0 <= W' < 2 ^ 64),
    forall (K0 : W' = 0 -> forall m' : word -> option byte, munch ([(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] ++ [(C + 88, C + 96); (pd + 56, pd + 64)]) m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo sp -> rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] -> rw_cells psegs m' (C + 88) [C8 (Z_to_bv 64 0)] -> rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))] -> rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [C8 (Z_to_bv 64 C)] -> forall y5 y6 y7 y11 y12 y13 y14 y15 y16 y17 y28 y29 y30 y31 : word, Q (MS (mkR x1 (Z_to_bv 64 sp) y3 y4 y5 y6 y7 x8 x9 (Z_to_bv 64 0) y11 y12 y13 y14 y15 y16 y17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y28 y29 y30 y31) F (ret_pc x1) fc None m' (seg_rom psegs))),
    forall (KW : W' <> 0 -> forall (m' : word -> option byte) (a3 a4 a5 a6 : word), munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m' -> wmono psegs m m' -> mem_inv psegs m' -> stk psegs m' lo (sp - 112) -> rw_cells psegs m' (sp - 112) [C8 (Z_to_bv 64 (shadow_of (S + 88))); C8 x27; C8 x26; C8 x25; C8 x24; C8 x23; C8 x22; C8 x21; C8 x20; C8 x19; C8 x18; C8 x9; C8 x8; C8 x1] -> rw_cells psegs m' C [C8 (Z_to_bv 64 pd)] -> rw_cells psegs m' (C + 88) [CB 8 j88] -> rw_cells psegs m' (C + 120) [C8 (Z_to_bv 64 (rebaseA S C lc)); C8 (Z_to_bv 64 (rebaseA S C dc))] -> rw_cells psegs m' (C + 160) [C8 (Z_to_bv 64 (C + (nx - S)))] -> rw_cells psegs m' (pd + 56) [CB 8 j56] -> shz0 psegs m' S 7176 -> shz0 psegs m' C 7176 -> shz0 psegs m' pd 112 -> evtF psegs RNG Q (MS (mkR (Z_to_bv 64 (AddrAU.f_inflateCopy + 1076)) (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 C) (Z_to_bv 64 pd) (Z_to_bv 64 W') (Z_to_bv 64 W) (Z_to_bv 64 whave) a3 a4 a5 a6 y17 (Z_to_bv 64 S) (Z_to_bv 64 (S + 88)) (Z_to_bv 64 W') y21 y22 (Z_to_bv 64 SHB) y24 y25 y26 y27 y28 y29 y30 y31) F (Z_to_bv 64 AddrAU.f___asan_memcpy) fc None m' (seg_rom psegs))),
    forall (LO0 : 0 <= lo),
    forall (SR : 0 < S /\ S + 7176 <= 2 ^ 47),
    forall (CRR : 0 < C /\ C + 7176 <= 2 ^ 47),
    forall (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47),
    forall (SVSB : 2147450880 <= SVS /\ SVS + 897 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (SVCB : 2147450880 <= SVC /\ SVC + 897 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (SVDB : 2147450880 <= SVD /\ SVD + 14 <= (addr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.Shadow.KHIGH)),
    forall (HN14 : Z.of_nat (length (repeat (Z_to_bv 8 0) 14)) = 14),
    forall (HN897 : Z.of_nat (length (repeat (Z_to_bv 8 0) 897)) = 897),
    forall (ESVS : id (SVS = (Z.shiftr S 3) + 2147450880)),
    forall (ESVC : id (SVC = (Z.shiftr C 3) + 2147450880)),
    forall (ESVD : id (SVD = (Z.shiftr pd 3) + 2147450880)),
    forall (W0 : W' <> 0),
    forall (WHC : rw_cells psegs m0 (S + 76) [C4 (Z_to_bv 64 whave)]),
    forall (W88 : rw_cells psegs m0 (S + 88) [C8 (Z_to_bv 64 W)]),
    forall (WHR : 0 <= whave < 2 ^ 32),
    forall (MU : munch [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m m0),
    forall (WM : wmono psegs m m0),
    forall (RD : ov_read_bytes psegs m (wa (SVC + 0)) 1 = Some [Z_to_bv 8 0]),
    forall (C0 : rw_cells psegs m0 C [C8 (Z_to_bv 64 pd)]),
    forall (RD0 : ov_read_bytes psegs m0 (wa (SVS + 15)) 1 = Some [Z_to_bv 8 0]),
    evtF psegs RNG Q (MS (TNode (TNode (TNode (TNode (TNode (TNode TEmpty (Some y31) TEmpty) (Some y15) TEmpty) (Some y7) (TNode TEmpty (Some (Z_to_bv 64 2147450880)) TEmpty)) (Some y3) (TNode (TNode TEmpty (Some (Z_to_bv 64 (S + 88))) TEmpty) (Some (Z_to_bv 64 lc)) (TNode TEmpty (Some y27) TEmpty))) (Some y1) (TNode (TNode (TNode TEmpty (Some y17) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some y25) TEmpty)) (Some y5) (TNode (TNode TEmpty (Some y21) TEmpty) (Some (Z_to_bv 64 (S + 1384))) (TNode TEmpty (Some y29) TEmpty)))) None (TNode (TNode (TNode (TNode TEmpty (Some y16) TEmpty) (Some (Z_to_bv 64 C)) (TNode TEmpty (Some y24) TEmpty)) (Some y4) (TNode (TNode TEmpty (Some (Z_to_bv 64 W')) TEmpty) (Some (Z_to_bv 64 (C + 1384))) (TNode TEmpty (Some y28) TEmpty))) (Some (Z_to_bv 64 (sp - 112))) (TNode (TNode (TNode TEmpty (Some (Z_to_bv 64 S)) TEmpty) (Some (Z_to_bv 64 pd)) (TNode TEmpty (Some y26) TEmpty)) (Some y6) (TNode (TNode TEmpty (Some y22) TEmpty) (Some y14) (TNode TEmpty (Some y30) TEmpty))))) F (Z_to_bv 64 (addr! (AddrAU.f_inflateCopy + 0x3b4))) fc None m0 (seg_rom psegs)).
  Proof.
    intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 WHC W88 WHR MU WM RD C0 RD0.
  (* next (+ 0x3b4): add a1,s2,160 ; srl ; add ; lbu shadow(S + 160) ; bnez ; ld a1 = next ; sub a3,a1,a3 ;
     srl a1,a3,2 ; li a4,1444 ; bltu a4,a1 -> unimp ; not a1,a2 ; bltu a1,a3 -> unimp ; add a1,s0,160 ; srl ; add ;
     lbu shadow(C + 160) ; bnez ; add a2,a2,a3 ; sd -> copy->next *)
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVS SVS S (S + 160) 20. all: sh_rd SZS 20. all: zstep. all: zstep.
  all: if_false.
  all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
  all: first [ trap_f KO9 | (rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; trap_f KO9) ].
  all: zstep. all: zstep.
  all: rewrite (lxor_ones64 (C + 1384)) by lia. all: unfold bv_ltu. all: rewrite ?unsigned_lit by lia. all: trap_f KO10.
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVC SVC C (C + 160) 20. all: sh_rd SZC 20. all: zstep. all: zstep.
  all: if_false.
  all: zstep.
  all: hideF PDM. all: hideF PDA. all: hideF SPD. all: hideF SM. all: zstep. all: unfold boxF in PDM, PDA, SPD, SM.
  all: replace (C + 1384 + (nx - (S + 1384))) with (C + (nx - S)) in C160 by lia.
  (* + 0x400: beqz s4 *)
  all: zstep.
  all: lazymatch goal with
       | H : _ <> 0 |- _ => brF_f KW0; clear KW0; pose proof (I : icf2_win) as WIN0
       | _ => brF_t KW0; clear KW0; lazymatch type of W0 with ?w = 0 => subst w end; pose proof (I : icf2_now) as NOW0
       end.
  (* a window (+ 0x404),      one step per sentence (WIN0): ld a0 = the slot (the shadow address of S + 88) ; lbu its
     byte ; bnez ; add a0,s2,76 ; srl ; add ; lb shadow(S + 76) ; ld a1 = state->window (via s3) ; bnez a2 ;
     lwu a2 = whave ; mv a0,s4 ; jal __asan_memcpy (ra + 0x434) *)
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_atx ESVS SVS S (S + 88) 11) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_rd SZS 11) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (sh_atx ESVS SVS S (S + 76) 9) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (sh_rd SZS 9) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (rewrite ?(sxb_small 0) by lia) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_win |- _ => (zstep) | _ => idtac end.
  (* no window (+ 0x438),      one step per sentence (NOW0): add a2,s0,88 ; srl a1 ; add a1 ; lbu shadow(C + 88) ;
     bnez ; sd s4 -> copy->window ; add a0,a0,56 ; srl ; add ; lbu shadow(pd + 56) ; beqz (taken, + 0x244) ;
     sd s0 -> dest->state ; j ; mv a0,a1 (the shadow byte, 0) and the epilogue (ic_ret written out) *)
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (sh_atx ESVC SVC C (C + 88) 11) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (sh_rd SZC 11) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (if_false) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (sh_atx ESVD SVD pd (pd + 56) 7) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (sh_rd SZD 7) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (if_true) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (hideF SM; hideF CM; hideF SC; zstep; unfold boxF in SM, CM, SC) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (release_frame FR ST sp) | _ => idtac end. all: lazymatch goal with | _ : icf2_now |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF_done) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (replace (sp - 112 + 112) with sp by lia) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_now |- _ => (eapply K0; [reflexivity | exact MU | exact WM | exact MI | exact ST | exact C0 | exact C88
                              | exact CLD | exact C160 | exact D56]) | _ => idtac end.
  all: try clear WIN0.
  (* the window's memcpy: a2 = whave *)
  all: replace (zx32 (Z_to_bv 64 whave)) with (Z_to_bv 64 whave)
         by (unfold zx32; rewrite unsigned_lit by lia; rewrite Z.mod_small by lia; reflexivity).
  all: replace (SVS + 11) with (Z.shiftr (S + 88) 3 + 2147450880) in *
         by (let E' := fresh "E'" in pose proof ESVS as E'; unfold id in E'; apply (shb_off S); [lia | lia | exact E' | lia | lia]).
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mm _) =>
         let SZS1 := fresh "SZS1" in let SZC1 := fresh "SZC1" in let SZD1 := fresh "SZD1" in
         assert (SZS1 : shz0 psegs mm S 7176)
           by (unfold shz0; rewrite (nshz_al S 7176) by (clear - S0 S8; first [exact S8| reflexivity| lia]);
               change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVS; rewrite <- ESVS; exact SZS);
         assert (SZC1 : shz0 psegs mm C 7176)
           by (unfold shz0; rewrite (nshz_al C 7176) by (clear - CC0 CC8; first [exact CC8| reflexivity| lia]);
               change (Z.to_nat (7176 / 8)) with 897%nat; unfold shadow_of, SHB; unfold id in ESVC; rewrite <- ESVC; exact SZC);
         assert (SZD1 : shz0 psegs mm pd 112)
           by (unfold shz0; rewrite (nshz_al pd 112) by (clear - PD0 PD8; first [exact PD8| reflexivity| lia]);
               change (Z.to_nat (112 / 8)) with 14%nat; unfold shadow_of, SHB; unfold id in ESVD; rewrite <- ESVD; exact SZD);
         eapply KW; [ assumption | exact MU | exact WM | exact MI | exact ST | exact FR | exact C0 | exact C88
                    | exact CLD | exact C160 | exact D56 | exact SZS1 | exact SZC1 | exact SZD1 ]
       end.
  Qed.

Lemma aicA_mc2_ok : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_icStmt.aicA_mc2.
Proof.
  unfold aicA_mc2.
  intros RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP BS BC SC ST MI FR LD NX SZS C0 C88 CLD C160 SZC D56 SZD LCR DCR LDE NXR WPR WB.
  cbv zeta. intros K0 KW.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & PI & PD0 & PD8 & PDM & PDA & PDI & PDV & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RPD & RPDS).
  destruct BS as (S0 & S8 & SM & SI & SLO & SPV & SPD & RS & RSS).
  destruct BC as (CC0 & CC8 & CM & CI & CLO & CPV & CPD & RC & RCS).
  unfold A_IC_RA_M2, A_IC_RA_M3, A_MEMCPY, aicA_frame, aicA_ret in *.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *. unfold HIGHMEM_LO in SPL.
  unfold amem_rng, HIGHMEM_LO, SHB in PVM, SM, PDM, CM.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SR : 0 < S /\ S + 7176 <= 2 ^ 47) by (clear - S0 SM; lia).
  assert (CRR : 0 < C /\ C + 7176 <= 2 ^ 47) by (clear - CC0 CM; lia).
  assert (PDR : 0 < pd /\ pd + 112 <= 2 ^ 47) by (clear - PD0 PDM; lia).
  (* 17b, FORM A: the premise on (lencode, distcode) as two implications, kept under `id` (away from every lia of the
     walk; opened at the two places that use it) *)
  assert (LDW : id ((S + 1384 <= lc -> lc <= S + 7156 -> S + 1384 <= dc /\ dc <= S + 7156)
                    /\ (S + 1384 <= dc -> dc <= S + 7156 -> S + 1384 <= lc /\ lc <= S + 7156))).
  { unfold id. split; intros H1 H2; apply (proj2 (Z.leb_le _ _)) in H1; apply (proj2 (Z.leb_le _ _)) in H2;
      rewrite H1, H2 in LDE; cbn [andb] in LDE.
    - symmetry in LDE. apply andb_true_iff in LDE. destruct LDE as [E1 E2]. split; apply Z.leb_le; assumption.
    - apply andb_true_iff in LDE. destruct LDE as [E1 E2]. split; apply Z.leb_le; assumption. }
  clear LDE.
  (* the source z_stream is not read here: its facts only slow lia *)
  clear PV0 PV8 PVM PVA PI PDV SPV CPV RPV RPVS.
  unfold shz0 in SZS, SZC, SZD. rewrite (nshz_al S 7176) in SZS by (clear - S0 S8; first [exact S8| reflexivity| lia]).
  rewrite (nshz_al C 7176) in SZC by (clear - CC0 CC8; first [exact CC8| reflexivity| lia]).
  rewrite (nshz_al pd 112) in SZD by (clear - PD0 PD8; first [exact PD8| reflexivity| lia]).
  change (Z.to_nat (7176 / 8)) with 897%nat in SZS, SZC. change (Z.to_nat (112 / 8)) with 14%nat in SZD.
  unfold shadow_of in SZS, SZC, SZD, RSS, RCS, RPDS, FR |- *. unfold SHB in SZS, SZC, SZD, RSS, RCS, RPDS, FR |- *.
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
  destruct (Z.eq_dec W' 0) as [W0|W0]; [clear WB| destruct (WB W0) as (WHC & W88 & WHR); clear WB].
  1: pose proof (munch_refl [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168); (C + 88, C + 96); (pd + 56, pd + 64)] m)
       as MU.
  2: pose proof (munch_refl [(C, C + 8); (C + 120, C + 136); (C + 160, C + 168)] m) as MU.
  all: pose proof (wmono_refl psegs m) as WM.
  (* + 0x2cc (17b l.120785): srl a0,s0,3 ; add ; lbu shadow(C) ; bnez ; sd s1 -> copy->strm *)
  (*      (         ): the 11-15 `all:` chains below one step per sentence *)
  all: zstep. all: zstep.
  all: replace (Z.shiftr C 3 + 2147450880) with (SVC + 0) by (unfold id in ESVC; rewrite ESVC; lia).
  all: sh_rd SZC 0. all: zstep. all: zstep. all: if_false.
  all: hideF PDM. all: hideF PDA. all: hideF SPD. all: hideF SM. 1: zstep. 2: zstep.
  all: unfold boxF in PDM, PDA, SPD, SM.
  (* + 0x2e0: add a1,s2,120 ; srl ; add ; lbu shadow(S + 120) ; bnez ; mv a0,s1 ; ld a1 = lencode ;
     add a3,s2,1384 ; add a2,s0,1384 ; bltu a1,a3 *)
  all: zstep. all: zstep. all: zstep. all: sh_atx ESVS SVS S (S + 120) 15. all: sh_rd SZS 15. all: zstep. all: zstep.
  all: if_false.
  all: zstep. all: zstep. all: zstep. all: zstep. all: zstep.
  (* lencode: below codes[] (taken: 17b goes to `next`, + 0x3b4) ; else UBSan's two checks, then bltu a4,a1: above
     (taken: + 0x3b4) *)
  all: lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KL1; zify_cond KL1 end.
  (* + 0x308: lui ; addw a4 = 2^64 - 5777 ; bltu a4,a3 -> unimp ; lui ; addw ; add a4 = S + 7160 ; li a5,3 ;
     bgeu a5,a4 -> unimp ; lui ; addw ; add a4 = S + 7156 ; bltu a4,a1 *)
  2,4: (zstep; zstep; zstep; trap_f KO1;
      zstep; zstep; zstep; zstep; zstep; trap_f KO2;
      zstep; zstep; zstep; zstep;
      lazymatch goal with |- evtF _ _ _ (MS _ _ (if ?c then _ else _) _ _ _ _) => destruct c eqn:KL2; zify_cond KL2 end).
  (* 17b: lencode INSIDE the table (+ 0x338): its rebase, then distcode's read and rebase on the same path; lencode
     OUTSIDE: the pc is `next` already, and distcode is outside too (the premise) *)
  all: let pin := eval vm_compute in (AddrAU.f_inflateCopy + 0x338) in
       lazymatch goal with
       | |- evtF _ _ _ (MS _ _ (Z_to_bv 64 pin) _ _ _ _) =>
           (* the premise: distcode is inside too *)
           (let X := fresh "X" in
            pose proof LDW as X; unfold id in X; destruct X as [X _];
            destruct (X ltac:(lia) ltac:(lia)) as [DCI1 DCI2]; clear X);
           pose proof (I : icf2_ins) as INS0
       | _ =>
           (* the premise: distcode is outside too *)
           assert (DCO : id (dc < S + 1384 \/ S + 7156 < dc))
             by (unfold id; let X := fresh "X" in
                 pose proof LDW as X; unfold id in X; destruct X as [_ X];
                 destruct (Z_lt_le_dec dc (S + 1384)) as [L|L]; [left; exact L|];
                 destruct (Z_lt_le_dec (S + 7156) dc) as [G|G]; [right; exact G|];
                 exfalso; destruct (X L G) as [X1 X2]; lia)
       end.
  (* the inside branch,      one step per sentence (INS0):
     + 0x338: sub a5,a1,a3 ; srl a1,a5,2 ; li a4,1444 ; bltu a4,a1 -> unimp ; not a4,a2 ; bltu a4,a5 -> unimp ;
     add a1,s0,120 ; srl a6 ; add a6 ; lbu shadow(C + 120) ; bnez ; add a5,a2,a5 ; sd -> copy->lencode *)
  all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (first [ trap_f KO3 | (rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; trap_f KO3) ]) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (rewrite (lxor_ones64 (C + 1384)) by lia; unfold bv_ltu; rewrite ?unsigned_lit by lia; trap_f KO4) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (sh_atx ESVC SVC C (C + 120) 15) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (sh_rd SZC 15) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. 
  1: lazymatch goal with | _ : icf2_ins |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  2: lazymatch goal with | _ : icf2_ins |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  3: lazymatch goal with | _ : icf2_ins |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  4: lazymatch goal with | _ : icf2_ins |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  5: lazymatch goal with | _ : icf2_ins |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  6: lazymatch goal with | _ : icf2_ins |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  (* + 0x36c: add a1,s2,128 ; srl a5 ; add a5 ; lbu shadow(S + 128) ; bnez ; ld a5 = distcode *)
  all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (sh_atx ESVS SVS S (S + 128) 16) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (sh_rd SZS 16) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (if_false) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end.
  (* + 0x384: sub a5,a5,a3 ; srl a1,a5,2 ; li a6,1444 ; bltu a6,a1 -> unimp ; bltu a4,a5 -> unimp (a4 is
     lencode's ~(C + 1384)) ; add a1,s0,128 ; srl a4 ; add a4 ; lbu shadow(C + 128) ; bnez ; add a5,a2,a5 ;
     sd -> copy->distcode *)
  all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (first [ trap_f KO7 | (rewrite ?Z.shiftr_div_pow2 by lia; change (2 ^ 2) with 4; trap_f KO7) ]) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (unfold bv_ltu; rewrite ?unsigned_lit by lia; trap_f KO8) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (sh_atx ESVC SVC C (C + 128) 16) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (sh_rd SZC 16) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. all: lazymatch goal with | _ : icf2_ins |- _ => (if_false) | _ => idtac end.
  all: lazymatch goal with | _ : icf2_ins |- _ => (zstep) | _ => idtac end. 
  1: lazymatch goal with | _ : icf2_ins |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  2: lazymatch goal with | _ : icf2_ins |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  3: lazymatch goal with | _ : icf2_ins |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  4: lazymatch goal with | _ : icf2_ins |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  5: lazymatch goal with | _ : icf2_ins |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  6: lazymatch goal with | _ : icf2_ins |- _ => (hideF PDM; hideF PDA; hideF SPD; hideF SM; zstep; unfold boxF in PDM, PDA, SPD, SM) | _ => idtac end.
  all: try clear INS0.
  (* the copy's two cells in the statement's words *)
  all: first [ rewrite <- (rebaseA_in S C lc ltac:(lia)) in CLD | rewrite <- (rebaseA_out S C lc ltac:(lia)) in CLD
             | (replace (C + 1384 + (lc - (S + 1384))) with (rebaseA S C lc) in CLD
                  by (rewrite (rebaseA_in S C lc) by lia; lia)) ].
  all: clear KL1; try clear KL2.
  all: first [ (lazymatch goal with DCO : id (_ < _ \/ _ < _) |- _ => rewrite <- (rebaseA_out S C dc DCO) in CLD; clear DCO end)
             | rewrite <- (rebaseA_in S C dc ltac:(lia)) in CLD
             | (replace (C + 1384 + (dc - (S + 1384))) with (rebaseA S C dc) in CLD
                  by (rewrite (rebaseA_in S C dc) by lia; lia)) ].
  all: try clear DCI1 DCI2.
  all: clear LDW.
  6: exact (aicA_mc2_t6 RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 WHC W88 WHR MU WM RD C0 RD0).
  5: exact (aicA_mc2_t5 RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 m1 m2 ST MI FR LD NX SZS C88 C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 WHC W88 WHR MU WM RD C0 RD0 RD1 RD2 RD3 CLD).
  4: exact (aicA_mc2_t4 RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 WHC W88 WHR MU WM RD C0 RD0).
  3: exact (aicA_mc2_t3 RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 m1 m2 ST MI FR LD NX SZS C88 C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 MU WM RD C0 RD0 RD1 RD2 RD3 CLD).
  2: exact (aicA_mc2_t2 RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 MU WM RD C0 RD0).
  1: exact (aicA_mc2_t1 RNG F fc sp lo pv pd S C W W' whave lc dc nx Q m j0 j88 j160 j56 x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 y1 y3 y4 y5 y6 y7 y10 y11 y12 y13 y14 y15 y16 y17 y21 y22 y24 y25 y26 y27 y28 y29 y30 y31 LO SP16 SPH SPL PD0 PD8 PDM PDA PDI LI RIMG RSTK RPD SVD RPDS S0 S8 SM SI SLO SPD RS SVS RSS CC0 CC8 CM CI CLO CPD RC SVC RCS SC m0 ST MI FR LD NX SZS C88 CLD C160 SZC D56 SZD LCR DCR NXR WPR K0 KW LO0 SR CRR PDR SVSB SVCB SVDB HN14 HN897 ESVS ESVC ESVD W0 MU WM RD C0 RD0).
Qed.
End Walk2.
