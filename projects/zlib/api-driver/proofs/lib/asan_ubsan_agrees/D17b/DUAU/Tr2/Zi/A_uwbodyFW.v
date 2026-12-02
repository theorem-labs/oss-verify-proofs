(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values).
   EDITS (             ,                     ): the tramp_alloc statics are AddrAU.d_tramp_* (as            's             row); absolute 11-15 addresses in comments dropped (each comment names its function).
   SPEED (             ,                      ,     ): 4 `do N zstep.` sentences are N single-zstep sentences in place (the same tactic run).
   RETARGET (             ; retarget_r5 of the r14 bundle,                 +               ): the 11-15 image top in the three SPI asserts is AddrAU.img_hi (proof only). *)
(* BOTH-image text Both/DUA/Zi/A_uwbodyFW.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the WALK part of the both twin of
   DUA/Zi/A_uwbodyF.v under the split by name. THE FOUR WALKS ARE RE-WALKED on the both listing of updatewindow's
   body (B l.119891-      , read line by line): uwA_win94, uwA_full94, uwA_done94, uwA_more94. They are cited only by
   Both/DUA/Zi/A_uwFromWinF. The both code against the ASan code:
   - registers through the body: s1 = end, s2 = S + 88, s3 = copy, s5 = SHB, s6 = S, s7 = shadow_of (S + 88); from
     + 0x104 on s0 = S + 72 and s8 = shadow_of (S + 72) (ASan: copy in s2, S + 88 in s3, the two shadow addresses in
     s8 / s7);
   - one more trap edge in the wsize = 0 block: `li a1,31 ; bltu a1,a0 -> unimp` (wbits <= 31);
   - before EACH of the three __asan_memcpy calls the source pointer `end - n` is tested by UBSan's pointer rule
     (`bltu s1,n -> unimp ; snez ; xor ; seqz ; xor ; beqz -> unimp`): the three heads that copy take the premise
     0 < end - copy (uwA_done94: only when 0 < copy);
   - before the first partial copy the destination W + wnext is tested the same way (no wrap, not NULL): closed by
     0 < W and the window's range;
   - on both partial paths `sd a0,0(sp)` spills &wnext into the frame's 8 spare bytes before the first copy and
     `ld a0,0(sp)` reads it back in the counters' block: the write set of uwA_done94 and uwA_more94 holds
     [sp - 112, sp - 104) (its first interval ends at sp - 104); the facts the stepper does not carry across that
     store (rt_cellsA, stk_shz0, shz, asan_win) are carried by hand (uwb_shz_spill, asan_win_wmono);
   - s4, s5, s9, s10, s11 are used and restored by the epilogue; the return value comes through `li s0,0 ; mv a0,s0`.
   The comments below are the ASan template's except the lines marked BOTH. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        A_uwbodyF.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* pc-inflate (ASan (B),                      item 2): auwA_from_win, updatewindow's body from +0xf0 (the window set)
(* reloc_lits: moved to the unpatched link (         ) *)
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   to its return on the set-16 dsl ASan image, in the footprint form:        's DU/Zi/H_uwrunU (uw_from_win) replayed
   through FpKitA with the shadow checks, and __asan_memcpy through mmap-port's rw_cells companion
   (D6A/CalleeR6a.asan_memcpy_run6aR). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeR6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel SymEx2Expr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require AsanEmbed.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Local Notation mem := (word -> option byte).
Local Notation AM_STK := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK.
Local Notation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
Local Notation asan_win := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.asan_win.
Local Notation win_shad_rng := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeF6a.win_shad_rng.
(* b5: the split by name (            's        of       ): the non-walk part of this text *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_uwbodyF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require UbChkA.   (* BOTH: lxor_lt1_eq, the `xor ; seqz` test *)

(* b5: the template's proof tactics (Local in the non-walk part, so they do not come through its Require) *)
Local Ltac sh_atg E X P off k :=
  replace (Z.shiftr (P + off) 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.sh_offS; [assumption | exact E' | lia]).
(** wrap a hypothesis in id, out of lia's sight (lia case-splits every disjunction it sees) *)
Local Ltac hide H := let T := type of H in change (id T) in H.
(** a disjoint_from side goal over literal-sized cells *)
Local Ltac disj := cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.disjoint_from OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cells_size OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.csize Nat.add length]; rewrite ?repeat_length; repeat split; try exact I; lia.

(** BOTH: a trap edge refuted by plain arithmetic; when it is not, the condition is printed *)
Local Ltac brP K :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K;
      [ exfalso; zify_cond K; first [ lia | (let T := type of K in idtac "BRP-LEFT" T; fail 1) ] | clear K ]
  end.
(** BOTH: UBSan's pointer rule `snez ; (xor ;) seqz ; xor ; beqz -> unimp`: the two tests of the condition are cases *)
Local Ltac ptr_ok K :=
  revert K;
  repeat match goal with |- context [?a <? ?b] => destruct (Z.ltb_spec a b) end;
  intro K;
  first [ lia
        | (vm_compute in K; discriminate K)
        | match goal with H0 : Z.lxor ?o ?k < 1 |- _ =>
            let HE := fresh "HE" in
            assert (HE : o = k) by (apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.UbChkA.lxor_lt1_eq; [lia | lia | exact H0]);
            lia end
        | match goal with H0 : 1 <= Z.lxor ?o ?k |- _ =>
            replace o with k in H0 by lia; rewrite Z.lxor_nilpotent in H0; lia end
        | (let T := type of K in idtac "PTR-LEFT" T; fail 1) ].
Local Ltac ptr_f K :=
  lazymatch goal with
  | |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF _ _ _ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS _ _ (if ?c then _ else _) _ _ _ _) =>
      destruct c eqn:K; [ exfalso; zify_cond K; ptr_ok K | clear K ]
  end.

(** BOTH: shz of a range of application memory across the spill into the frame's 8 spare bytes *)
Lemma uwb_shz_spill : forall (m m' : mem) sp P len, 0 <= P -> 0 < len ->
  ((0 <= P /\ P + len <= 2147450880) \/ (17594333495296 <= P /\ P + len <= 2 ^ 47)) ->
  17594333495296 <= sp - 112 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m P len -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 112, sp - 104)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' P len.
Proof.
  intros m m' sp P len P0 L0 HR HS SZ MU.
  destruct (sh_band P len L0 HR) as (B1 & B2).
  eapply shz_munch; [exact P0| exact L0| exact SZ| exact MU|].
  cbn [disjoint_from]. lia.
Qed.

Section Body.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.RunConst.runConstT}.
Hypothesis MCR : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.CalleeR6a.asan_memcpy_run6aR.   (** wsize in hand; copy >= wsize ? FULL : PART *)

(** [uwA_win94]: +0xf0 to +0x168: wsize = 0 sets wsize = 1 << wbits, whave = wnext = 0 (three 4-byte stores);
    s0 = S + 60, s7 = shadow_of (S + 60) (U: uwU_win_norm and the wsize test) *)
Lemma uwA_win94 : forall RNG (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
    (e copy wbits wsize whave wnext W : Z)
    (y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y24 y25 y26 y27 y28 y29 y30 y31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_geo sp lo pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_fp RNG sp pv S ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m S wbits wsize whave wnext W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 68) 28 ->
  0 <= wbits <= 15 -> (wsize = 0 \/ wsize = 2 ^ wbits) -> 0 <= whave < 2 ^ 32 -> 0 <= wnext < 2 ^ 32 ->
  (forall (m' : mem) (a0 a1 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(S + 72, S + 88)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m' S wbits (2 ^ wbits) (if wsize =? 0 then 0 else whave)
                                           (if wsize =? 0 then 0 else wnext) W ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (S + 68) 28 ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
       (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (S + 72)) (Z_to_bv 64 e) a0 a1 y12 y13 y14
                y15 y16 y17 (Z_to_bv 64 (S + 88)) (Z_to_bv 64 copy) y20 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 S)
                (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 88))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 72))) y25 y26 y27 y28 y29 y30 y31)
           F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.A_UW_94) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 y8 (Z_to_bv 64 e) y10 y11 y12 y13 y14
             y15 y16 y17 (Z_to_bv 64 (S + 88)) (Z_to_bv 64 copy) y20 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 S)
             (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 88))) y24 y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.A_UW_WIN) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m e copy wbits wsize whave wnext W
    y1 y3 y4 y5 y6 y7 y8 y10 y11 y12 y13 y14 y15 y16 y17 y20 y24 y25 y26 y27 y28 y29 y30 y31
    GEO FP MI WC SZS WBR WSZ WHR WNR K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_WIN, A_UW_94, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold amem_rng, HIGHMEM_LO, SHB in SM.
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]). unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  assert (SSA : Z.shiftr (S + 68) 3 + 2147450880 + 4 <= S + 68 \/ S + 96 <= Z.shiftr (S + 68) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (SS0 : 0 <= Z.shiftr (S + 68) 3 + 2147450880)
    by (rewrite Z.shiftr_div_pow2 by lia; change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  assert (P2 : 1 <= 2 ^ wbits <= 2 ^ 15) by (split; [pose proof (Z.pow_pos_nonneg 2 wbits ltac:(lia) ltac:(lia)); lia| apply Z.pow_le_mono_r; lia]).
  change (2 ^ 15) with 32768 in P2.
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  pose proof (munch_refl [(S + 72, S + 88)] m) as MU. pose proof (wmono_refl psegs m) as WM.
  (* add s0,s6,60 ; srl s7 ; add s7 ; lb shadow(S + 60) ; bnez ; lw a0 = wsize ; bnez a0 *)
  unfold SHB. zstep. zstep. zstep. sh_atg ESVS SVS S 72 1. A_u16.shz_rd SZS 1.
  zstep. zstep. if_false.
  zstep. rewrite (sx32_small wsize) by lia.
  assert (FOLD : forall m', u8ro psegs m' SVS (repeat (Z_to_bv 8 0) 4) -> shz0 psegs m' (S + 68) 28).
  { intros m' H. unfold shz0. rewrite (nshz_S68 S) by (first [exact S8 | lia]).
    unfold shadow_of, SHB. unfold id in ESVS. rewrite <- ESVS. exact H. }
  assert (E60 : SVS + 1 = shadow_of (S + 72))
    by (unfold shadow_of, SHB; unfold id in ESVS; rewrite ESVS; rewrite !Z.shiftr_div_pow2 by lia;
        change (2 ^ 3) with 8; Z.div_mod_to_equations; lia).
  destruct WSZ as [WZ|WNZ].
  - subst wsize. zstep. if_false.
    (* BOTH (l.119898-      ): add a0,s6,68 ; srl a1 ; add a1 ; lb shadow(S + 68) ; bnez ; lw a0 = wbits ;
       li a1,31 ; bltu a1,a0 -> unimp ; lb a1,0(s8) ; bnez a1 *)
    zstep. zstep. zstep. sh_atg ESVS SVS S 68 0. A_u16.shz_rd SZS 0. zstep. zstep. if_false.
    zstep. rewrite (sx32_small wbits) by lia.
    zstep. zstep. brP KU.
    A_u16.shz_rd SZS 1. zstep. zstep. if_false.
    (* li a1,1 ; sllw a1 = 1 << wbits ; add a0,s6,68 ; sw a1 -> wsize *)
    zstep. zstep. try rewrite (unsigned_lit wbits) by lia. rewrite (shl1_swrap wbits) by lia. zstep. zstep.
    (* srl a1,a0,3 ; add a1 ; lb shadow(S + 68) ; bnez ; sw zero -> wnext *)
    zstep. zstep. sh_atg ESVS SVS S 80 2. A_u16.shz_rd SZS 2. zstep. zstep. if_false. zstep.
    (* add a0,s6,64 ; srl ; add ; lb shadow(S + 64) ; bnez ; sw zero -> whave *)
    zstep. zstep. zstep. sh_atg ESVS SVS S 76 1. A_u16.shz_rd SZS 1. zstep. zstep. if_false. zstep.
    rewrite E60.
    eapply K; [exact MU | exact WM | exact MI | exact (conj WC WCw) | exact (FOLD _ SZS)].
  - assert (WS0 : (wsize =? 0) = false) by (apply Z.eqb_neq; lia). rewrite WS0 in K.
    zstep. brF_t K1. clear K1.
    rewrite E60. rewrite WNZ in WC.
    eapply K; [exact MU | exact WM | exact MI | exact (conj WC WCw) | exact (FOLD _ SZS)].
Qed.   (** the ra of the full __asan_memcpy *)

(** [uwA_full94]: +0x168 with copy >= wsize (= 1 << wbits) to the return: the window = the last wsize copied bytes,
    whave = wsize, wnext = 0 (U: uw_full_run) *)
Lemma uwA_full94 : forall RNG (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
    (e copy wbits wh wn W : Z) (bs dcb junk : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y3 y4 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_geo sp lo pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_fp RNG sp pv S ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 112) AM_STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_frame sp m junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m S wbits (2 ^ wbits) wh wn W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 68) 28 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 ^ wbits)) bs] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
  0 <= wbits <= 15 -> 0 <= wh < 2 ^ 32 -> 0 <= wn < 2 ^ 32 -> 2 ^ wbits <= copy < 2 ^ 31 -> copy <= e ->
  0 < e - copy ->   (* BOTH: `end - wsize` is not NULL at the copy *)
  0 < W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng W (2 ^ wbits) -> (W + 2 ^ wbits <= sp - 112 - AM_STK \/ sp <= W) ->
  (W + 2 ^ wbits <= S + 68 \/ S + 96 <= W) -> (W + 2 ^ wbits <= e - copy \/ e <= W) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W (2 ^ wbits) -> asan_win m W (2 ^ wbits) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG W (2 ^ wbits) -> win_shad_rng RNG W (2 ^ wbits) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (e - copy) copy -> (e <= sp - 112 - AM_STK \/ sp <= e - copy) -> (e <= S + 68 \/ S + 96 <= e - copy) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (e - copy) copy -> asan_win m (e - copy) copy -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (e - copy) copy ->
  win_shad_rng RNG (e - copy) copy ->
  (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 112 - AM_STK, sp - 112); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112 - AM_STK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112)); (S + 68, S + 96);
            (W, W + 2 ^ wbits)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 112) AM_STK ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m' S wbits (2 ^ wbits) (2 ^ wbits) 0 W ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 ^ wbits)) (skipn (Z.to_nat (copy - 2 ^ wbits)) dcb)] ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (S + 72)) (Z_to_bv 64 e) z10 z11 z12 y13 y14
             y15 y16 y17 (Z_to_bv 64 (S + 88)) (Z_to_bv 64 copy) y20 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 S)
             (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 88))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 72))) y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.A_UW_94) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m e copy wbits wh wn W bs dcb junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT SZ0 FR WC SZS WB DB DL WBR WHR WNR CR EC PZ W0 WI WM0 WST WS WE WSZ WAW RW RWW
    SM0 SST SSE SSZ SAW RSR RSW K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_94, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  unfold amem_rng, HIGHMEM_LO, SHB in SM, WM0, SM0. unfold HIGHMEM_LO in SPL.
  assert (P2 : 1 <= 2 ^ wbits <= 2 ^ 15) by (split; [pose proof (Z.pow_pos_nonneg 2 wbits ltac:(lia) ltac:(lia)); lia| apply Z.pow_le_mono_r; lia]).
  change (2 ^ 15) with 32768 in P2.
  set (ws := 2 ^ wbits) in *. clearbody ws.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrAU.img_hi + 4096 <= sp - 4208) by lia.
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]). unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  destruct (shS_facts S S8 S0 ltac:(clear - SM S0; lia)) as (SSA & SSB1 & SSB2).
  (* the stack window's shadow *)
  destruct (shStk sp SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  pose proof (shS_stk S sp S8 SP16 ltac:(clear - SA LO; lia) ltac:(clear - S0; lia)) as SKS.
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SSTK := shadow_of (sp - 112 - 4096)) in *.
  assert (WTOP : W + ws <= 2 ^ 47) by (clear - WM0 P2; lia).
  assert (ETOP : e <= 2 ^ 47) by (clear - SM0 CR; lia).
  (* lia splits every disjunction in sight: hide them; each side goal unhides the ones it needs *)
  hide PVM. hide PVA. hide PS. hide SA. hide SM. hide WM0. hide WST. hide WS. hide WE. hide SM0. hide SST. hide SSE.
  hide SSA. hide SKS.
  pose proof (munch_refl [(S + 68, S + 96)] m) as MU. pose proof (wmono_refl psegs m) as WMO.
  (* lb shadow(S + 60) ; bnez ; lwu a2 = wsize ; sext.w a0,a2 ; bgeu s2,a0 -> +0x230 *)
  unfold shadow_of, SHB. sh_atg ESVS SVS S 72 1. A_u16.shz_rd SZS 1.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_lit ws) by lia. zstep. rewrite Z.add_0_r, (swrap32_small ws) by lia.
  zstep. brF_t K1. clear K1.
  (* BOTH + 0x28c (l.119989-      ): bltu s1,a2 -> unimp ; snez a0,s1 ; xor a1,s1,a2 ; seqz a1 ; xor a0,a0,a1 ;
     beqz a0 -> unimp (end - wsize is not NULL) ; lbu shadow(S + 88) ; bnez ; ld a0 = window ; sub a1,s1,a2 ; jal *)
  zstep. brP KP0.
  zstep. zstep. zstep. zstep. zstep. ptr_f KP1.
  sh_atg ESVS SVS S 88 3. A_u16.shz_rd SZS 3.
  zstep. zstep. if_false. zstep. zstep. zstep.
  (* __asan_memcpy(W, end - wsize, wsize): the last wsize copied bytes *)
  set (k := Z.to_nat (copy - ws)).
  assert (DB2 : bytes_at psegs m (e - ws) (skipn k dcb)).
  { pose proof DB as DB0. rewrite <- (firstn_skipn k dcb) in DB0. apply bytes_at_app in DB0. destruct DB0 as [_ DB0].
    rewrite length_firstn in DB0.
    replace (e - copy + Z.of_nat (Nat.min k (length dcb))) with (e - ws) in DB0 by (subst k; lia). exact DB0. }
  assert (LK : length (skipn k dcb) = Z.to_nat ws) by (rewrite length_skipn; subst k; lia).
  pose proof (proj2 (stk_split psegs m lo (sp - 112 - 4096) (sp - 112) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m (sp - 112 - 4096) 4096)
    by (eapply stk_mappedA; [exact STW| lia| lia| lia]).
  assert (SHZ1 : 0 < ws -> shz psegs m (e - ws) ws /\ shz psegs m W ws
                                  /\ asan_win m (e - ws) ws /\ asan_win m W ws).
  { intros _. split; [eapply shz_sub; [exact SSZ| lia| lia| lia| lia]|].
    split; [apply shz0_shz; [lia| lia| exact WSZ]|].
    split; [eapply asan_win_sub; [exact SAW| lia| lia| lia]| exact WAW]. }
  assert (RWS1 : 0 < ws -> win_shad_rng RNG (e - ws) ws /\ win_shad_rng RNG W ws).
  { intros _. split; [eapply win_shad_rng_sub; [exact RSW| lia| lia| lia| lia]| exact RWW]. }
  assert (RSTKW : rng RNG (sp - 112 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  assert (RSR1 : rng RNG (e - ws) ws) by (eapply rng_sub; [exact RSR| lia| lia]).
  eapply (amcR MCR RNG Q m F fc) with (spc := sp - 112) (D := W) (Sr := e - ws) (n := ws)
    (src := skipn k dcb) (junk := bs);
    [ reflexivity | lia | lia | lia | lia | lia | lia | exact DB2 | exact LK | exact WB | unfold id in WE; lia
    | exact SHZ1 | exact RT
    | exact MI | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SZ0 | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; unfold id in WST; lia
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; unfold id in SST; lia
    | exact RIMG | exact RSTKW
    | exact RSR1 | exact RW | exact RWS1 | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DC1 MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU1, SZ1. rewrite NSTK in MU1. fold SSTK in MU1.
  rewrite ret_pc_even by lia.
  rewrite ESTK in SKS, K.
  (* carry the walk's facts across the call: it wrote W, the stack window and the window's shadow *)
  assert (WC1 : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits); C4 (Z_to_bv 64 ws); C4 (Z_to_bv 64 wh);
                                          C4 (Z_to_bv 64 wn)])
    by (eapply rw_cells_transport; [exact WC| exact MU1| exact WM1| unfold id in WS, SA, SM; disj]).
  assert (WC1w : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)])
    by (eapply rw_cells_transport; [exact WCw| exact MU1| exact WM1| unfold id in WS, SA, SM; disj]).
  lazymatch type of FR with rw_cells _ _ ?a ?cs =>
    assert (FR1 : rw_cells psegs m1 a cs)
      by (eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| unfold id in WST; disj]) end.
  assert (SZS1 : u8ro psegs m1 SVS (repeat (Z_to_bv 8 0) 4))
    by (unfold u8ro in *; eapply bytes_at_transport; [exact SZS| exact MU1| unfold id in WM0, SKS; disj]).
  assert (ST1 : stk psegs m1 lo (sp - 112)) by (eapply stk_wmonoA; [exact ST| lia| exact WM1]).
  assert (RT1 : rt_cellsA m1).
  { apply (rt_cellsA_eq_on m m1 RT). intros x Hx. apply MU1. cbn [outside]. lia. }
  clear WC FR SZS ST.
  (* the stores below write S + 64 / S + 68: the stepper needs S apart from the frame, its shadow and W *)
  unfold id in SA, SSA, WS, SM. hide MU1.   (* MU1 is the call's munch: no store of the walk lies in it *)
  pose proof (munch_refl [(S + 68, S + 96)] m1) as MU2. pose proof (wmono_refl psegs m1) as WM2.
  (* +0x244: add a0,s6,68 ; srl a1 ; add a1 ; lb shadow(S + 68) ; bnez ; sw zero -> wnext *)
  zstep. zstep. zstep. sh_atg ESVS SVS S 80 2. A_u16.shz_rd SZS1 2. zstep. zstep. if_false. zstep.
  (* lb shadow(S + 60) through s7 ; bnez ; add a1,s6,64 ; srl a0 ; add a0 ; lb shadow(S + 64) ; lw a2 = wsize ; bnez *)
  A_u16.shz_rd SZS1 1.
  zstep. zstep. if_false.
  zstep. zstep. zstep. sh_atg ESVS SVS S 76 1. A_u16.shz_rd SZS1 1. zstep. zstep. rewrite (sx32_small ws) by lia.
  zstep. if_false.
  (* li a0,0 ; sw a2 -> whave ; j ; the 13 restores ; add sp ; ret *)
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST1 sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 112)] => replace (a + 112) with sp by lia end.
  unfold id in MU1.
  assert (SZ2 : stk_shz0 psegs m2 (sp - 112) 4096).
  { unfold stk_shz0, shz0, u8ro in *. fold SSTK in SZ1 |- *. eapply bytes_at_transport; [exact SZ1| exact MU2|].
    rewrite repeat_length, NSTK. cbn [disjoint_from]. split; [lia| exact I]. }
  assert (RT2 : rt_cellsA m2).
  { apply (rt_cellsA_eq_on m1 m2 RT1). intros x Hx. apply MU2. cbn [outside]. split; [lia| exact I]. }
  eapply K; [ | exact WM1 | exact MI1 | exact RT2 | exact ST1 | exact SZ2 | exact (conj WC1 WC1w) | exact DC1 ].
  eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
    unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia.
Qed.   (** the ra of the first partial __asan_memcpy *)

(** [uwA_done94]: +0x168 with copy <= wsize - wnext (copy < wsize): ONE __asan_memcpy into the window at wnext;
    wnext += copy (0 at wsize), whave += copy below wsize (U: uw_part_done) *)
Lemma uwA_done94 : forall RNG (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
    (e copy wbits wh wn W : Z) (bs dcb junk : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y3 y4 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_geo sp lo pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_fp RNG sp pv S ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 112) AM_STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_frame sp m junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m S wbits (2 ^ wbits) wh wn W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 68) 28 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 ^ wbits)) bs] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
  0 <= wbits <= 15 -> 0 <= wh <= 2 ^ wbits -> 0 <= wn <= 2 ^ wbits -> 0 <= copy <= 2 ^ wbits - wn ->
  copy < 2 ^ wbits -> copy <= e -> e < 2 ^ 64 ->
  (0 < copy -> 0 < e - copy) ->   (* BOTH: `end - copy` is not NULL at the copy *)
  0 < W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng W (2 ^ wbits) -> (W + 2 ^ wbits <= sp - 112 - AM_STK \/ sp <= W) ->
  (W + 2 ^ wbits <= S + 68 \/ S + 96 <= W) -> (copy = 0 \/ W + 2 ^ wbits <= e - copy \/ e <= W) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W (2 ^ wbits) -> asan_win m W (2 ^ wbits) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG W (2 ^ wbits) -> win_shad_rng RNG W (2 ^ wbits) ->
  (e <= sp - 112 - AM_STK \/ sp <= e - copy) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (e - copy) copy ->
  (0 < copy ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (e - copy) copy /\ (e <= sp - 112 - AM_STK \/ sp <= e - copy) /\ (e <= S + 68 \/ S + 96 <= e - copy)
     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (e - copy) copy /\ asan_win m (e - copy) copy
     /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (e - copy) copy /\ win_shad_rng RNG (e - copy) copy) ->
  (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 112 - AM_STK, sp - 104); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112 - AM_STK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112)); (S + 68, S + 96);
            (W, W + 2 ^ wbits)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 112) AM_STK ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m' S wbits (2 ^ wbits) (if wh <? 2 ^ wbits then wh + copy else wh)
                                           (if wn + copy =? 2 ^ wbits then 0 else wn + copy) W ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 ^ wbits)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.lblit bs (Z.to_nat wn) dcb)] ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (S + 72)) (Z_to_bv 64 e) z10 z11 z12 y13 y14
             y15 y16 y17 (Z_to_bv 64 (S + 88)) (Z_to_bv 64 copy) y20 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 S)
             (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 88))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 72))) y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.A_UW_94) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m e copy wbits wh wn W bs dcb junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT SZ0 FR WC SZS WB DB DL WBR WHR WNR CR CN EC ETOP PZ W0 WI WM0 WST WS WE WSZ WAW RW RWW SST0 RSR1 SRC K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_94, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  unfold amem_rng, HIGHMEM_LO, SHB in SM, WM0, SRC. unfold HIGHMEM_LO in SPL.
  assert (P2 : 1 <= 2 ^ wbits <= 2 ^ 15) by (split; [pose proof (Z.pow_pos_nonneg 2 wbits ltac:(lia) ltac:(lia)); lia| apply Z.pow_le_mono_r; lia]).
  change (2 ^ 15) with 32768 in P2.
  set (ws := 2 ^ wbits) in *. clearbody ws.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrAU.img_hi + 4096 <= sp - 4208) by lia.
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]). unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  destruct (shS_facts S S8 S0 ltac:(clear - SM S0; lia)) as (SSA & SSB1 & SSB2).
  destruct (shStk sp SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  pose proof (shS_stk S sp S8 SP16 ltac:(clear - SA LO; lia) ltac:(clear - S0; lia)) as SKS.
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SSTK := shadow_of (sp - 112 - 4096)) in *.
  assert (WTOP : W + ws <= 2 ^ 47) by (clear - WM0 P2; lia).
  assert (STOP : S + 96 <= 2 ^ 47) by (clear - SM; lia).
  hide PVM. hide PVA. hide PS. hide SA. hide SM. hide WM0. hide WST. hide WS. hide WE. hide SSA. hide SKS. hide SRC.
  pose proof (munch_refl [(sp - 112, sp - 104)] m) as MU. pose proof (wmono_refl psegs m) as WMO.   (* BOTH: the spill *)
  (* lb shadow(S + 60) ; bnez ; lwu a2 = wsize ; sext.w a0,a2 ; bgeu s2,a0 (copy < wsize: on) *)
  unfold shadow_of, SHB. sh_atg ESVS SVS S 72 1. A_u16.shz_rd SZS 1.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_lit ws) by lia. zstep. rewrite Z.add_0_r, (swrap32_small ws) by lia.
  zstep. brF_f K1. clear K1.
  (* +0x17c: add s4,s6,68 ; srl s10 ; add s10 ; lb shadow(S + 68) ; bnez ; lwu a0 = wnext ; subw s11 ; mv s9 ; bltu *)
  zstep. zstep. zstep. sh_atg ESVS SVS S 80 2. A_u16.shz_rd SZS 2. zstep. zstep. if_false.
  zstep. rewrite (zx32_lit wn) by lia. zstep.
  rewrite (swrap32_small (ws - wn)) by lia. zstep. zstep. brF_f K2. clear K2. zstep.
  (* BOTH + 0x1c0 (l.119938-      ): lbu shadow(S + 88) ; bnez ; sd a0,0(sp) (the spill of &wnext into the frame's 8
     spare bytes) ; ld a1 = window ; add a0 = W + wnext ; bltu a0,a1 -> unimp ; snez a1 ; seqz a2,a0 ; xor ;
     beqz -> unimp ; sll ; srl a1 = copy ; bltu s1,a1 -> unimp ; snez s4,s1 ; xor a2,s1,a1 ; seqz ; xor a2,s4,a2 ;
     beqz -> unimp (end - copy is not NULL when copy > 0) ; sub a1 = end - copy ; sll ; srl a2 = copy ; jal *)
  sh_atg ESVS SVS S 88 3. A_u16.shz_rd SZS 3. zstep. zstep. if_false.
  unfold id in SA, WST.
  zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc0 _) =>
    first [ is_var mc0; rename mc0 into mspill | set (mspill := mc0) in * ] end.
  hide SA. hide WST.
  (* BOTH: the facts the stepper does not carry across the spill *)
  assert (RTc : rt_cellsA mspill)
    by (apply (rt_cellsA_eq_on m mspill RT); intros x Hx; apply MU; cbn [outside]; split; [lia| exact I]).
  assert (SZ0c : stk_shz0 psegs mspill (sp - 112) 4096)
    by (unfold stk_shz0, shz0, u8ro in *; fold SSTK in SZ0 |- *; eapply bytes_at_transport; [exact SZ0| exact MU|];
        rewrite repeat_length, NSTK; cbn [disjoint_from]; split; [lia| exact I]).
  zstep. zstep.
  zstep. brP KQ0.
  zstep. zstep. zstep. zstep. ptr_f KQ1.
  zstep. zstep. rewrite (Z.mod_small copy 4294967296) by lia.
  zstep. brP KQ2.
  zstep. zstep. zstep. zstep. zstep. ptr_f KQ3.
  zstep. zstep. zstep. rewrite (Z.mod_small copy 4294967296) by lia. zstep.
  (* __asan_memcpy(W + wnext, end - copy, copy) over the window's middle third *)
  assert (BL : length bs = Z.to_nat ws) by (destruct WB as [[[BW _] _] _]; exact BW).
  rewrite <- BL in WB.
  destruct (cb_split3 mspill W bs (Z.to_nat wn) (Z.to_nat copy) WB ltac:(lia)) as (WA & WMID & WCC).
  rewrite Z2Nat.id in WMID by lia. rewrite !Z2Nat.id in WCC by lia.
  pose proof (proj2 (stk_split psegs mspill lo (sp - 112 - 4096) (sp - 112) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped mspill (sp - 112 - 4096) 4096)
    by (eapply stk_mappedA; [exact STW| lia| lia| lia]).
  assert (SHZ1m : 0 < copy -> shz psegs m (e - copy) copy /\ shz psegs m (W + wn) copy
                             /\ asan_win m (e - copy) copy /\ asan_win m (W + wn) copy).
  { intros C0. unfold id in SRC. destruct (SRC C0) as (_ & _ & _ & SSZ & SAW & _).
    split; [exact SSZ|]. split; [eapply (shz_sub m W ws); [apply shz0_shz; [lia| lia| exact WSZ]| lia| lia| lia| lia]|].
    split; [exact SAW| eapply asan_win_sub; [exact WAW| lia| lia| lia]]. }
  (* BOTH: the same four facts after the spill *)
  assert (SHZ1 : 0 < copy -> shz psegs mspill (e - copy) copy /\ shz psegs mspill (W + wn) copy
                             /\ asan_win mspill (e - copy) copy /\ asan_win mspill (W + wn) copy).
  { intros C0. destruct (SHZ1m C0) as (A1 & A2 & A3 & A4).
    unfold id in SRC. destruct (SRC C0) as (SRM & _).
    split; [eapply (uwb_shz_spill m mspill sp (e - copy) copy); [lia| lia| exact SRM| lia| exact A1| exact MU]|].
    split; [eapply (uwb_shz_spill m mspill sp (W + wn) copy); [lia| lia| unfold id in WM0; lia| lia| exact A2| exact MU]|].
    split; [exact (asan_win_wmono m mspill _ _ A3 WMO)| exact (asan_win_wmono m mspill _ _ A4 WMO)]. }
  assert (RWS1 : 0 < copy -> win_shad_rng RNG (e - copy) copy /\ win_shad_rng RNG (W + wn) copy).
  { intros C0. unfold id in SRC. destruct (SRC C0) as (_ & _ & _ & _ & _ & _ & RSW).
    split; [exact RSW| eapply win_shad_rng_sub; [exact RWW| lia| lia| lia| lia]]. }
  assert (RDW : rng RNG (W + wn) copy) by (eapply rng_sub; [exact RW| lia| lia]).
  assert (RSTKW : rng RNG (sp - 112 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  eapply (amcR MCR RNG Q mspill F fc) with (spc := sp - 112) (D := W + wn) (Sr := e - copy) (n := copy)
    (src := dcb) (junk := firstn (Z.to_nat copy) (skipn (Z.to_nat wn) bs));
    [ reflexivity | lia | lia | lia | lia | lia | lia | exact DB | lia | exact WMID | unfold id in WE; lia
    | exact SHZ1 | exact RTc
    | exact MI | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SZ0c | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; unfold id in WST; lia
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia
    | exact RIMG | exact RSTKW | exact RSR1 | exact RDW | exact RWS1 | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DC1 MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU1, SZ1. rewrite NSTK in MU1. fold SSTK in MU1.
  rewrite ret_pc_even by lia.
  rewrite ESTK in SKS, K.
  (* carry the walk's facts across the call *)
  assert (WC1 : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits); C4 (Z_to_bv 64 ws); C4 (Z_to_bv 64 wh);
                                          C4 (Z_to_bv 64 wn)])
    by (eapply rw_cells_transport; [exact WC| exact MU1| exact WM1| unfold id in WS, SA, SM; disj]).
  assert (WC1w : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)])
    by (eapply rw_cells_transport; [exact WCw| exact MU1| exact WM1| unfold id in WS, SA, SM; disj]).
  lazymatch type of FR with rw_cells _ _ ?a ?cs =>
    assert (FR1 : rw_cells psegs m1 a cs)
      by (eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| unfold id in WST; disj]) end.
  assert (SZS1 : u8ro psegs m1 SVS (repeat (Z_to_bv 8 0) 4))
    by (unfold u8ro in *; eapply bytes_at_transport; [exact SZS| exact MU1| unfold id in WM0, SKS; disj]).
  assert (WA1 : rw_cells psegs m1 W [CB (Z.to_nat wn) (firstn (Z.to_nat wn) bs)])
    by (eapply rw_cells_transport; [exact WA| exact MU1| exact WM1| unfold id in WST, WM0; disj]).
  assert (WCC1 : rw_cells psegs m1 (W + wn + copy) [CB (length bs - Z.to_nat wn - Z.to_nat copy) (skipn (Z.to_nat wn + Z.to_nat copy) bs)])
    by (eapply rw_cells_transport; [exact WCC| exact MU1| exact WM1| unfold id in WST, WM0; disj]).
  assert (ST1 : stk psegs m1 lo (sp - 112)) by (eapply stk_wmonoA; [exact ST| lia| exact WM1]).
  assert (RT1 : rt_cellsA m1).
  { apply (rt_cellsA_eq_on mspill m1 RTc). intros x Hx. apply MU1. cbn [outside]. lia. }
  (* the window after the copy: its three thirds glued back *)
  assert (WIN1 : rw_cells psegs m1 W [CB (Z.to_nat ws) (lblit bs (Z.to_nat wn) dcb)]).
  { assert (LA : length (firstn (Z.to_nat wn) bs) = Z.to_nat wn) by (rewrite length_firstn; lia).
    assert (LC : length (skipn (Z.to_nat wn + Z.to_nat copy) bs) = (length bs - Z.to_nat wn - Z.to_nat copy)%nat)
      by (rewrite length_skipn; lia).
    unfold lblit. replace (Z.to_nat wn + length dcb)%nat with (Z.to_nat wn + Z.to_nat copy)%nat by lia.
    replace (Z.to_nat ws) with (length (firstn (Z.to_nat wn) bs ++ dcb ++ skipn (Z.to_nat wn + Z.to_nat copy) bs))
      by (rewrite !length_app; lia).
    apply cb_merge3.
    - rewrite LA. exact WA1.
    - rewrite LA. replace (length dcb) with (Z.to_nat copy) by lia. rewrite Z2Nat.id by lia. exact DC1.
    - rewrite LA, LC. replace (W + Z.of_nat (Z.to_nat wn) + Z.of_nat (length dcb)) with (W + wn + copy) by lia.
      exact WCC1. }
  clear WC FR SZS ST WA WCC WMID WA1 WCC1 DC1.
  unfold id in SA, SSA, WS, SM. hide MU1.
  pose proof (munch_refl [(S + 68, S + 96)] m1) as MU2. pose proof (wmono_refl psegs m1) as WM2.
  (* +0x1cc: bgeu s11,s2 (wsize - wnext >= copy) -> +0x288 *)
  zstep. brF_t K3. clear K3.
  (* lb shadow(S + 68) ; bnez ; lb a1 = shadow(S + 60) ; lw a0 = wnext ; bnez a1 ; lw a1 = wsize ; addw ; xor ; seqz ;
     addi ; and *)
  (* BOTH + 0x338 (l.120032-      ): lb shadow(S + 80) ; bnez ; lb a1 = shadow(S + 72) ; ld a0,0(sp) (the spilled
     &wnext) ; lw a0 = wnext ; bnez a1 *)
  A_u16.shz_rd SZS1 2. A_u16.shz_rd SZS1 1.
  zstep. zstep. if_false. zstep. zstep. zstep. rewrite (sx32_small wn) by lia. zstep. if_false.
  zstep. rewrite (sx32_small ws) by lia. zstep. zstep. zstep. zstep. zstep.
  rewrite (swrap32_small (wn + copy)) by lia. rewrite (Z.mod_small (wn + copy)) by lia.
  rewrite (andmask_eq (wn + copy) ws) by lia.
  (* add a0,s6,64 ; sw a2 -> wnext ; srl a2,a0,3 ; add s5 ; lb shadow(S + 64) ; bnez ; lw a2 = whave ; bgeu a2,a1 *)
  zstep. zstep. zstep. zstep. sh_atg ESVS SVS S 76 1. A_u16.shz_rd SZS1 1. zstep. zstep. if_false.
  zstep. rewrite (sx32_small wh) by lia. zstep.
  unfold id in MU1.
  destruct (Z_lt_ge_dec wh ws) as [WHL|WHG].
  - brF_f K4. clear K4.
    (* lb shadow(S + 64) through s5 ; bnez ; add a2,a2,s9 ; sw a2 -> whave *)
    (* BOTH: lb shadow(S + 76) through s5 ; bnez ; li s0,0 ; add a2,a2,s9 ; sw a2 -> whave *)
    A_u16.shz_rd SZS1 1. zstep. zstep. if_false. zstep. zstep. zstep.
    replace (wh <? ws) with true in K by (symmetry; apply Z.ltb_lt; lia).
    (* BOTH: j + 0x2f8 ; mv a0,s0 ; the 13 restores ; add sp ; ret *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST1 sp. zstep.
    apply evtF_done.
    match goal with |- context [Z_to_bv 64 (?a + 112)] => replace (a + 112) with sp by lia end.
    lazymatch goal with |- Q (MS _ _ _ _ _ ?mf _) =>
      assert (SZ2 : stk_shz0 psegs mf (sp - 112) 4096)
        by (unfold stk_shz0, shz0, u8ro in *; fold SSTK in SZ1 |- *; eapply bytes_at_transport; [exact SZ1| exact MU2|];
            rewrite repeat_length, NSTK; cbn [disjoint_from]; split; [lia| exact I]);
      assert (RT2 : rt_cellsA mf)
        by (apply (rt_cellsA_eq_on m1 mf RT1); intros x Hx; apply MU2; cbn [outside]; split; [lia| exact I]) end.
    eapply K; [ | eapply wmono_trans; [exact WMO| exact WM1] | exact MI1 | exact RT2 | exact ST1 | exact SZ2 | exact (conj WC1 WC1w) | exact WIN1 ].
    eapply munch_trans; [eapply munch_weaken; [| exact MU]|];
      [unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia|].
    eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
      unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx WNR CR; intuition lia.
  - brF_t K4. clear K4.
    replace (wh <? ws) with false in K by (symmetry; apply Z.ltb_ge; lia).
    (* BOTH + 0x3a0: li s0,0 ; j + 0x2f8 ; mv a0,s0 ; the 13 restores ; add sp ; ret *)
    zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR1 ST1 sp. zstep.
    apply evtF_done.
    match goal with |- context [Z_to_bv 64 (?a + 112)] => replace (a + 112) with sp by lia end.
    lazymatch goal with |- Q (MS _ _ _ _ _ ?mf _) =>
      assert (SZ2 : stk_shz0 psegs mf (sp - 112) 4096)
        by (unfold stk_shz0, shz0, u8ro in *; fold SSTK in SZ1 |- *; eapply bytes_at_transport; [exact SZ1| exact MU2|];
            rewrite repeat_length, NSTK; cbn [disjoint_from]; split; [lia| exact I]);
      assert (RT2 : rt_cellsA mf)
        by (apply (rt_cellsA_eq_on m1 mf RT1); intros x Hx; apply MU2; cbn [outside]; split; [lia| exact I]) end.
    eapply K; [ | eapply wmono_trans; [exact WMO| exact WM1] | exact MI1 | exact RT2 | exact ST1 | exact SZ2 | exact (conj WC1 WC1w) | exact WIN1 ].
    eapply munch_trans; [eapply munch_weaken; [| exact MU]|];
      [unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia|].
    eapply munch_trans; [eapply munch_weaken; [| exact MU1]| eapply munch_weaken; [| exact MU2]];
      unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx WNR CR; intuition lia.
Qed.   (** the ra of the second partial __asan_memcpy *)

(** [uwA_more94]: +0x168 with wsize - wnext < copy < wsize: the first d = wsize - wnext copied bytes at wnext, the
    remaining copy - d at 0; whave = wsize, wnext = copy - d (U: uw_part_more) *)
Lemma uwA_more94 : forall RNG (F : bvmap 5 word) (fc : bv 32) (sp lo pv S : Z) (Q : machine_state -> Prop) (m : mem)
    (e copy wbits wh wn W : Z) (bs dcb junk : list byte)
    (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word)
    (y1 y3 y4 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31 : word),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_geo sp lo pv S -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_fp RNG sp pv S ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m lo (sp - 112) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m -> rt_cellsA m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 112) AM_STK ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uwA_frame sp m junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m S wbits (2 ^ wbits) wh wn W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (S + 68) 28 ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 ^ wbits)) bs] ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.bytes_at OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (e - copy) dcb -> Z.of_nat (length dcb) = copy ->
  0 <= wbits <= 15 -> 0 <= wh <= 2 ^ wbits -> 0 <= wn <= 2 ^ wbits -> 2 ^ wbits - wn < copy < 2 ^ wbits -> copy <= e ->
  0 < e - copy ->   (* BOTH: `end - n` is not NULL at the two copies *)
  0 < W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= W -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng W (2 ^ wbits) -> (W + 2 ^ wbits <= sp - 112 - AM_STK \/ sp <= W) ->
  (W + 2 ^ wbits <= S + 68 \/ S + 96 <= W) -> (W + 2 ^ wbits <= e - copy \/ e <= W) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m W (2 ^ wbits) -> asan_win m W (2 ^ wbits) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG W (2 ^ wbits) -> win_shad_rng RNG W (2 ^ wbits) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng (e - copy) copy -> (e <= sp - 112 - AM_STK \/ sp <= e - copy) -> (e <= S + 68 \/ S + 96 <= e - copy) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (e - copy) copy -> asan_win m (e - copy) copy -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (e - copy) copy ->
  win_shad_rng RNG (e - copy) copy ->
  (forall (m' : mem) (t0 t1 t2 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word),
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.munch [(sp - 112 - AM_STK, sp - 104); (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112 - AM_STK), OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (sp - 112)); (S + 68, S + 96);
            (W, W + 2 ^ wbits)] m m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.wmono OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m m' ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Mem.mem_inv OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' -> rt_cellsA m' -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.stk OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' lo sp -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.StackA.stk_shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' (sp - 112) AM_STK ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.uw_blk m' S wbits (2 ^ wbits) (2 ^ wbits) (copy - (2 ^ wbits - wn)) W ->
     OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m' W [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB (Z.to_nat (2 ^ wbits))
                            (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.lblit (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_updwinStmt.lblit bs (Z.to_nat wn) (firstn (Z.to_nat (2 ^ wbits - wn)) dcb)) 0
                                   (skipn (Z.to_nat (2 ^ wbits - wn)) dcb))] ->
     Q (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR x1 (Z_to_bv 64 sp) y3 y4 t0 t1 t2 x8 x9 (Z_to_bv 64 0) a1 a2 a3 a4 a5 a6 a7
               x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 t3 t4 t5 t6) F (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.ret_pc x1) fc None m' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs))) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.evtF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs RNG Q
    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.MState.MS (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Frame.mkR y1 (Z_to_bv 64 (sp - 112)) y3 y4 y5 y6 y7 (Z_to_bv 64 (S + 72)) (Z_to_bv 64 e) z10 z11 z12 y13 y14
             y15 y16 y17 (Z_to_bv 64 (S + 88)) (Z_to_bv 64 copy) y20 (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB) (Z_to_bv 64 S)
             (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 88))) (Z_to_bv 64 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of (S + 72))) y25 y26 y27 y28 y29 y30 y31)
        F (Z_to_bv 64 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi.A_uwbodyF.A_UW_94) fc None m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.PropExec.seg_rom OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs)).
Proof.
  intros RNG F fc sp lo pv S Q m e copy wbits wh wn W bs dcb junk x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27
    y1 y3 y4 y5 y6 y7 z10 z11 z12 y13 y14 y15 y16 y17 y20 y25 y26 y27 y28 y29 y30 y31
    GEO FP ST MI RT SZ0 FR WC SZS WB DB DL WBR WHR WNR CR EC PZ W0 WI WM0 WST WS WE WSZ WAW RW RWW
    SM0 SST SSE SSZ SAW RSR RSW K.
  destruct GEO as (LO & SP16 & SPH & SPL & PV0 & PV8 & PVM & PVA & S0 & S8 & SM & SA & PS & SI & LI).
  destruct FP as (RIMG & RSTK & RPV & RPVS & RS & RSS).
  unfold A_UW_94, uwA_frame, uw_blk, uw_cells in *. destruct WC as (WC & WCw).
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in *.
  unfold amem_rng, HIGHMEM_LO, SHB in SM, WM0, SM0. unfold HIGHMEM_LO in SPL.
  assert (P2 : 1 <= 2 ^ wbits <= 2 ^ 15) by (split; [pose proof (Z.pow_pos_nonneg 2 wbits ltac:(lia) ltac:(lia)); lia| apply Z.pow_le_mono_r; lia]).
  change (2 ^ 15) with 32768 in P2.
  set (ws := 2 ^ wbits) in *. clearbody ws.
  set (d := ws - wn) in *. assert (Ed : d = ws - wn) by reflexivity. clearbody d.
  set (c2 := copy - d). assert (Ec : c2 = copy - d) by reflexivity. clearbody c2.
  assert (LO0 : 0 <= lo) by (destruct ST as [? _]; assumption).
  assert (SPR : 0 <= sp <= 2 ^ 47) by lia.
  assert (SPI : AddrAU.img_hi + 4096 <= sp - 4208) by lia.
  unfold shz0 in SZS. rewrite (nshz_S68 S) in SZS by (first [exact S8 | lia]). unfold shadow_of in SZS, RSS. unfold SHB in SZS, RSS.
  destruct (shS_facts S S8 S0 ltac:(clear - SM S0; lia)) as (SSA & SSB1 & SSB2).
  destruct (shStk sp SP16 ltac:(lia) SPH) as (NSTK & ESTK & SKB1 & SKB2).
  pose proof (shS_stk S sp S8 SP16 ltac:(clear - SA LO; lia) ltac:(clear - S0; lia)) as SKS.
  (* the second copy's source and destination shadows, apart from the stack window's shadow *)
  pose proof (sh_apart_stk (e - c2) c2 sp ltac:(clear - SM0 Ec CR Ed WNR EC; lia) ltac:(lia) SP16 ltac:(lia)
                ltac:(clear - SST Ec CR Ed EC WNR; lia)) as SKR.
  pose proof (sh_apart_stk W c2 sp ltac:(lia) ltac:(lia) SP16 ltac:(lia) ltac:(clear - WST Ec CR Ed WNR; lia)) as SKW.
  pose proof (sh_band (e - c2) c2 ltac:(lia) ltac:(clear - SM0 Ec CR Ed WNR EC; lia)) as SBR.
  pose proof (sh_band W c2 ltac:(lia) ltac:(clear - WM0 Ec CR Ed WNR; lia)) as SBW.
  assert (HN3 : Z.of_nat (length (repeat (Z_to_bv 8 0) 3)) = 3) by (rewrite repeat_length; reflexivity).
  assert (HN4 : Z.of_nat (length (repeat (Z_to_bv 8 0) 4)) = 4) by (rewrite repeat_length; reflexivity).
  set (SVS := Z.shiftr (S + 68) 3 + 2147450880) in *.
  assert (ESVS : id (SVS = Z.shiftr (S + 68) 3 + 2147450880)) by reflexivity. clearbody SVS.
  set (SSTK := shadow_of (sp - 112 - 4096)) in *.
  assert (WTOP : W + ws <= 2 ^ 47) by (clear - WM0 P2; lia).
  assert (ETOP : e <= 2 ^ 47) by (clear - SM0 CR Ed; lia).
  assert (STOP : S + 96 <= 2 ^ 47) by (clear - SM; lia).
  hide PVM. hide PVA. hide PS. hide SA. hide SM. hide WM0. hide WST. hide WS. hide WE. hide SM0. hide SST. hide SSE.
  hide SSA. hide SKS. hide SKR. hide SKW.
  pose proof (munch_refl [(sp - 112, sp - 104)] m) as MU. pose proof (wmono_refl psegs m) as WMO.   (* BOTH: the spill *)
  (* lb shadow(S + 60) ; bnez ; lwu a2 = wsize ; sext.w a0,a2 ; bgeu s2,a0 (copy < wsize: on) *)
  unfold shadow_of, SHB. sh_atg ESVS SVS S 72 1. A_u16.shz_rd SZS 1.
  zstep. zstep. if_false.
  zstep. rewrite (zx32_lit ws) by lia. zstep. rewrite Z.add_0_r, (swrap32_small ws) by lia.
  zstep. brF_f K1. clear K1.
  (* +0x17c: add s4,s6,68 ; srl s10 ; add s10 ; lb shadow(S + 68) ; bnez ; lwu a0 = wnext ; subw s11 = d ; mv s9 ; bltu *)
  zstep. zstep. zstep. sh_atg ESVS SVS S 80 2. A_u16.shz_rd SZS 2. zstep. zstep. if_false.
  zstep. rewrite (zx32_lit wn) by lia. zstep.
  rewrite (swrap32_small (ws - wn)) by lia. rewrite <- Ed. zstep. zstep. brF_t K2. clear K2.
  (* BOTH + 0x1c0 (l.119938-      ): lbu shadow(S + 88) ; bnez ; sd a0,0(sp) (the spill of &wnext into the frame's 8
     spare bytes) ; ld a1 = window ; add a0 = W + wnext ; bltu a0,a1 -> unimp ; snez a1 ; seqz a2,a0 ; xor ;
     beqz -> unimp ; sll ; srl a1 = copy ; bltu s1,a1 -> unimp ; snez s4,s1 ; xor a2,s1,a1 ; seqz ; xor a2,s4,a2 ;
     beqz -> unimp (end - copy is not NULL) ; sub a1 = end - copy ; sll ; srl a2 = d ; jal *)
  sh_atg ESVS SVS S 88 3. A_u16.shz_rd SZS 3. zstep. zstep. if_false.
  unfold id in SA, WST, SST.
  zstep.
  lazymatch goal with |- evtF _ _ _ (MS _ _ _ _ _ ?mc0 _) =>
    first [ is_var mc0; rename mc0 into mspill | set (mspill := mc0) in * ] end.
  hide SA. hide WST. hide SST.
  (* BOTH: the facts the stepper does not carry across the spill *)
  assert (RTc : rt_cellsA mspill)
    by (apply (rt_cellsA_eq_on m mspill RT); intros x Hx; apply MU; cbn [outside]; split; [lia| exact I]).
  assert (SZ0c : stk_shz0 psegs mspill (sp - 112) 4096)
    by (unfold stk_shz0, shz0, u8ro in *; fold SSTK in SZ0 |- *; eapply bytes_at_transport; [exact SZ0| exact MU|];
        rewrite repeat_length, NSTK; cbn [disjoint_from]; split; [lia| exact I]).
  assert (SSZc : shz psegs mspill (e - copy) copy)
    by (eapply (uwb_shz_spill m mspill sp (e - copy) copy); [lia| lia| unfold id in SM0; lia| lia| exact SSZ| exact MU]).
  assert (WSZc : shz psegs mspill W ws)
    by (eapply (uwb_shz_spill m mspill sp W ws);
        [lia| lia| unfold id in WM0; lia| lia| apply shz0_shz; [lia| lia| exact WSZ]| exact MU]).
  assert (SAWc : asan_win mspill (e - copy) copy) by exact (asan_win_wmono m mspill _ _ SAW WMO).
  assert (WAWc : asan_win mspill W ws) by exact (asan_win_wmono m mspill _ _ WAW WMO).
  zstep. zstep.
  zstep. brP KQ0.
  zstep. zstep. zstep. zstep. ptr_f KQ1.
  zstep. zstep. rewrite (Z.mod_small copy 4294967296) by lia.
  zstep. brP KQ2.
  zstep. zstep. zstep. zstep. zstep. ptr_f KQ3.
  zstep. zstep. zstep. rewrite (Z.mod_small d 4294967296) by lia. zstep.
  (* the first __asan_memcpy(W + wnext, end - copy, d): the window's tail gets the copy's first d bytes *)
  assert (BL : length bs = Z.to_nat ws) by (destruct WB as [[[BW _] _] _]; exact BW).
  rewrite <- BL in WB.
  destruct (cb_split3 mspill W bs (Z.to_nat wn) (Z.to_nat d) WB ltac:(lia)) as (WA & WMID & WCC).
  rewrite Z2Nat.id in WMID by lia. rewrite !Z2Nat.id in WCC by lia.
  pose proof DB as DB0. rewrite <- (firstn_skipn (Z.to_nat d) dcb) in DB0. apply bytes_at_app in DB0.
  destruct DB0 as [DB1 DB2]. rewrite length_firstn in DB2.
  replace (e - copy + Z.of_nat (Nat.min (Z.to_nat d) (length dcb))) with (e - c2) in DB2 by lia.
  pose proof (proj2 (stk_split psegs mspill lo (sp - 112 - 4096) (sp - 112) ST ltac:(lia))) as STW.
  assert (MAPW : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped mspill (sp - 112 - 4096) 4096)
    by (eapply stk_mappedA; [exact STW| lia| lia| lia]).
  assert (SHZ1 : 0 < d -> shz psegs mspill (e - copy) d /\ shz psegs mspill (W + wn) d
                          /\ asan_win mspill (e - copy) d /\ asan_win mspill (W + wn) d).
  { intros D0. split; [eapply (shz_sub mspill (e - copy) copy); [exact SSZc| lia| lia| lia| lia]|].
    split; [eapply (shz_sub mspill W ws); [exact WSZc| lia| lia| lia| lia]|].
    split; [eapply asan_win_sub; [exact SAWc| lia| lia| lia]| eapply asan_win_sub; [exact WAWc| lia| lia| lia]]. }
  assert (RWS1 : 0 < d -> win_shad_rng RNG (e - copy) d /\ win_shad_rng RNG (W + wn) d).
  { intros D0. split; [eapply win_shad_rng_sub; [exact RSW| lia| lia| lia| lia]|].
    eapply win_shad_rng_sub; [exact RWW| lia| lia| lia| lia]. }
  assert (RSR1 : rng RNG (e - copy) d) by (eapply rng_sub; [exact RSR| lia| lia]).
  assert (RDW : rng RNG (W + wn) d) by (eapply rng_sub; [exact RW| lia| lia]).
  assert (RSTKW : rng RNG (sp - 112 - 4096) 4096) by (eapply rng_sub; [exact RSTK| lia| lia]).
  eapply (amcR MCR RNG Q mspill F fc) with (spc := sp - 112) (D := W + wn) (Sr := e - copy) (n := d)
    (src := firstn (Z.to_nat d) dcb) (junk := firstn (Z.to_nat d) (skipn (Z.to_nat wn) bs));
    [ reflexivity | lia | lia | lia | lia | lia | lia | exact DB1 | rewrite length_firstn; lia | exact WMID
    | unfold id in WE; lia | exact SHZ1 | exact RTc
    | exact MI | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SZ0c | exact MAPW
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; unfold id in WST; lia
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; unfold id in SST; lia
    | exact RIMG | exact RSTKW | exact RSR1 | exact RDW | exact RWS1 | ].
  intros t0' t1' t2' a1' a2' a3' a4' a5' a6' a7' t3' t4' t5' t6' m1 DC1 MU1 WM1 SZ1 MI1.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU1, SZ1. rewrite NSTK in MU1. fold SSTK in MU1.
  rewrite ret_pc_even by lia.
  rewrite ESTK in SKS, K.
  (* carry the walk's facts across the first call *)
  assert (WC1 : rw_cells psegs m1 (S + 68) [C4 (Z_to_bv 64 wbits); C4 (Z_to_bv 64 ws); C4 (Z_to_bv 64 wh);
                                          C4 (Z_to_bv 64 wn)])
    by (eapply rw_cells_transport; [exact WC| exact MU1| exact WM1| unfold id in WS, SA, SM; disj]).
  assert (WC1w : rw_cells psegs m1 (S + 88) [C8 (Z_to_bv 64 W)])
    by (eapply rw_cells_transport; [exact WCw| exact MU1| exact WM1| unfold id in WS, SA, SM; disj]).
  lazymatch type of FR with rw_cells _ _ ?a ?cs =>
    assert (FR1 : rw_cells psegs m1 a cs)
      by (eapply rw_cells_transport; [exact FR| exact MU1| exact WM1| unfold id in WST; disj]) end.
  assert (SZS1 : u8ro psegs m1 SVS (repeat (Z_to_bv 8 0) 4))
    by (unfold u8ro in *; eapply bytes_at_transport; [exact SZS| exact MU1| unfold id in WM0, SKS; disj]).
  assert (WA1 : rw_cells psegs m1 W [CB (Z.to_nat wn) (firstn (Z.to_nat wn) bs)])
    by (eapply rw_cells_transport; [exact WA| exact MU1| exact WM1| unfold id in WST, WM0; disj]).
  assert (WCC1 : rw_cells psegs m1 (W + wn + d) [CB (length bs - Z.to_nat wn - Z.to_nat d) (skipn (Z.to_nat wn + Z.to_nat d) bs)])
    by (eapply rw_cells_transport; [exact WCC| exact MU1| exact WM1| unfold id in WST, WM0; disj]).
  assert (DB21 : bytes_at psegs m1 (e - c2) (skipn (Z.to_nat d) dcb))
    by (eapply bytes_at_transport; [exact DB2| exact MU1| rewrite length_skipn; unfold id in WE, SST, SM0; disj]).
  assert (ST1 : stk psegs m1 lo (sp - 112)) by (eapply stk_wmonoA; [exact ST| lia| exact WM1]).
  assert (RT1 : rt_cellsA m1).
  { apply (rt_cellsA_eq_on mspill m1 RTc). intros x Hx. apply MU1. cbn [outside]. lia. }
  (* the second call's shadow facts, carried across the first call *)
  assert (SHZR : shz psegs m1 (e - c2) c2).
  { eapply shz_munch; [lia| lia| eapply (shz_sub mspill (e - copy) copy); [exact SSZc| lia| lia| lia| lia]| exact MU1|].
    unfold id in SKR, WM0. cbn [disjoint_from]. lia. }
  assert (SHZW : shz psegs m1 W c2).
  { eapply shz_munch; [lia| lia| eapply (shz_sub mspill W ws); [exact WSZc| lia| lia| lia| lia]
                       | exact MU1|].
    unfold id in SKW, WM0. cbn [disjoint_from]. lia. }
  assert (AWR : asan_win m1 (e - c2) c2) by (eapply asan_win_wmono; [eapply asan_win_sub; [exact SAWc| lia| lia| lia]| exact WM1]).
  assert (AWW : asan_win m1 W c2) by (eapply asan_win_wmono; [eapply asan_win_sub; [exact WAWc| lia| lia| lia]| exact WM1]).
  (* the window after the first copy *)
  set (src1 := firstn (Z.to_nat d) dcb) in *.
  set (bs1 := lblit bs (Z.to_nat wn) src1).
  assert (LS1 : length src1 = Z.to_nat d) by (subst src1; rewrite length_firstn; lia).
  assert (WIN1 : rw_cells psegs m1 W [CB (length bs1) bs1]).
  { assert (LA : length (firstn (Z.to_nat wn) bs) = Z.to_nat wn) by (rewrite length_firstn; lia).
    assert (LC : length (skipn (Z.to_nat wn + Z.to_nat d) bs) = (length bs - Z.to_nat wn - Z.to_nat d)%nat)
      by (rewrite length_skipn; lia).
    subst bs1. unfold lblit. rewrite LS1. apply cb_merge3.
    - rewrite LA. exact WA1.
    - rewrite LA, LS1. rewrite Z2Nat.id by lia. exact DC1.
    - rewrite LA, LS1, LC. replace (W + Z.of_nat (Z.to_nat wn) + Z.of_nat (Z.to_nat d)) with (W + wn + d) by lia.
      exact WCC1. }
  assert (LB1 : length bs1 = Z.to_nat ws) by (subst bs1; rewrite lblit_length; lia).
  clear WC FR SZS ST WA WCC WMID WA1 WCC1 DC1 DB DB1 DB2.
  hide MU1.
  (* +0x1cc: bgeu s11,s2 (d < copy: on) ; lbu shadow(S + 72) ; bnez ; subw s2 = copy - d ; ld a0 = window ; sll ; srl ;
     sub a1 ; jal *)
  zstep. brF_f K3. clear K3.
  (* BOTH + 0x21c (l.119961-      ): subw s3 = copy - d ; sll ; srl a2 ; bltu s1,a2 -> unimp ; xor a0,s1,a2 ; seqz ;
     xor a0,s4,a0 ; beqz -> unimp (end - c2 is not NULL) ; lbu shadow(S + 88) ; bnez ; ld a0 = window ; sub a1 ; jal *)
  zstep. rewrite (swrap32_small (copy - d)) by lia. rewrite <- Ec.
  zstep. zstep. rewrite (Z.mod_small c2 4294967296) by lia.
  zstep. brP KR0.
  zstep. zstep. zstep. zstep. ptr_f KR1.
  A_u16.shz_rd SZS1 3. zstep. zstep. if_false.
  zstep. zstep. zstep.
  (* the second __asan_memcpy(W, end - c2, c2): the window's head gets the rest of the copy *)
  destruct (cb_split3 m1 W bs1 0 (Z.to_nat c2) WIN1 ltac:(lia)) as (WA2 & WMID2 & WCC2).
  cbn [skipn firstn Nat.add] in WMID2, WCC2. rewrite Z.add_0_r in WMID2, WCC2. rewrite Z2Nat.id in WCC2 by lia.
  pose proof (proj2 (stk_split psegs m1 lo (sp - 112 - 4096) (sp - 112) ST1 ltac:(lia))) as STW1.
  assert (MAPW1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.mapped m1 (sp - 112 - 4096) 4096)
    by (eapply stk_mappedA; [exact STW1| lia| lia| lia]).
  assert (SHZ2 : 0 < c2 -> shz psegs m1 (e - c2) c2 /\ shz psegs m1 W c2 /\ asan_win m1 (e - c2) c2 /\ asan_win m1 W c2)
    by (intros _; split; [exact SHZR| split; [exact SHZW| split; [exact AWR| exact AWW]]]).
  assert (RWS2 : 0 < c2 -> win_shad_rng RNG (e - c2) c2 /\ win_shad_rng RNG W c2).
  { intros _. split; [eapply win_shad_rng_sub; [exact RSW| lia| lia| lia| lia]|].
    eapply win_shad_rng_sub; [exact RWW| lia| lia| lia| lia]. }
  assert (RSR2 : rng RNG (e - c2) c2) by (eapply rng_sub; [exact RSR| lia| lia]).
  assert (RDW2 : rng RNG W c2) by (eapply rng_sub; [exact RW| lia| lia]).
  eapply (amcR MCR RNG Q m1 F fc) with (spc := sp - 112) (D := W) (Sr := e - c2) (n := c2)
    (src := skipn (Z.to_nat d) dcb) (junk := firstn (Z.to_nat c2) bs1);
    [ reflexivity | lia | lia | lia | lia | lia | lia | exact DB21 | rewrite length_skipn; lia | exact WMID2
    | unfold id in WE; lia | exact SHZ2 | exact RT1
    | exact MI1 | unfold HIGHMEM_LO, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; lia | lia | exact SZ1 | exact MAPW1
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; unfold id in WST; lia
    | unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK; unfold id in SST; lia
    | exact RIMG | exact RSTKW | exact RSR2 | exact RDW2 | exact RWS2 | ].
  intros t0'' t1'' t2'' a1'' a2'' a3'' a4'' a5'' a6'' a7'' t3'' t4'' t5'' t6'' m2 DC2 MU2 WM2 SZ2 MI2.
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Callee6a.AM_STK in MU2, SZ2. rewrite NSTK in MU2. fold SSTK in MU2.
  rewrite ret_pc_even by lia.
  (* carry the facts across the second call *)
  assert (WC2 : rw_cells psegs m2 (S + 68) [C4 (Z_to_bv 64 wbits); C4 (Z_to_bv 64 ws); C4 (Z_to_bv 64 wh);
                                          C4 (Z_to_bv 64 wn)])
    by (eapply rw_cells_transport; [exact WC1| exact MU2| exact WM2| unfold id in WS, SA, SM; disj]).
  assert (WC2w : rw_cells psegs m2 (S + 88) [C8 (Z_to_bv 64 W)])
    by (eapply rw_cells_transport; [exact WC1w| exact MU2| exact WM2| unfold id in WS, SA, SM; disj]).
  lazymatch type of FR1 with rw_cells _ _ ?a ?cs =>
    assert (FR2 : rw_cells psegs m2 a cs)
      by (eapply rw_cells_transport; [exact FR1| exact MU2| exact WM2| unfold id in WST; disj]) end.
  assert (SZS2 : u8ro psegs m2 SVS (repeat (Z_to_bv 8 0) 4))
    by (unfold u8ro in *; eapply bytes_at_transport; [exact SZS1| exact MU2| unfold id in WM0, SKS; disj]).
  assert (WCC2' : rw_cells psegs m2 (W + c2) [CB (length bs1 - 0 - Z.to_nat c2) (skipn (Z.to_nat c2) bs1)])
    by (eapply rw_cells_transport; [exact WCC2| exact MU2| exact WM2| unfold id in WST, WM0; disj]).
  assert (ST2 : stk psegs m2 lo (sp - 112)) by (eapply stk_wmonoA; [exact ST1| lia| exact WM2]).
  assert (RT2 : rt_cellsA m2).
  { apply (rt_cellsA_eq_on m1 m2 RT1). intros x Hx. apply MU2. cbn [outside]. lia. }
  assert (WIN2 : rw_cells psegs m2 W [CB (Z.to_nat ws) (lblit bs1 0 (skipn (Z.to_nat d) dcb))]).
  { assert (LS2 : length (skipn (Z.to_nat d) dcb) = Z.to_nat c2) by (rewrite length_skipn; lia).
    unfold lblit at 1. cbn [firstn app Nat.add]. rewrite LS2.
    replace (Z.to_nat ws) with (length ([] ++ skipn (Z.to_nat d) dcb ++ skipn (Z.to_nat c2) bs1))
      by (rewrite !length_app, !length_skipn; cbn [length]; lia).
    apply cb_merge3.
    - cbn [length]. apply (rw_cells_CB0'' m2 W). lia.
    - cbn [length]. rewrite LS2. change (Z.of_nat 0) with 0. rewrite Z.add_0_r. exact DC2.
    - cbn [length firstn]. rewrite LS2, length_skipn.
      replace (W + Z.of_nat (length (firstn 0 bs1)) + Z.of_nat (Z.to_nat c2)) with (W + c2) by (rewrite firstn_O; cbn [length]; lia).
      replace (length bs1 - Z.to_nat c2)%nat with (length bs1 - 0 - Z.to_nat c2)%nat by lia. exact WCC2'. }
  clear WC1 FR1 SZS1 ST1 WCC2 WCC2' WA2 WMID2 DC2 WIN1 DB21.
  unfold id in SA, SSA, WS, SM. hide MU2.
  pose proof (munch_refl [(S + 68, S + 96)] m2) as MU3. pose proof (wmono_refl psegs m2) as WM3.
  (* +0x1f0: lb shadow(S + 68) ; bnez ; sw s2 -> wnext ; lb shadow(S + 60) ; bnez ; add a1,s6,64 ; srl ; add ;
     lb shadow(S + 64) ; lw a2 = wsize ; beqz -> li a0,0 ; sw a2 -> whave ; j ; the epilogue *)
  A_u16.shz_rd SZS2 2. zstep. zstep. if_false. zstep.
  A_u16.shz_rd SZS2 1.
  zstep. zstep. if_false.
  zstep. zstep. zstep. sh_atg ESVS SVS S 76 1. A_u16.shz_rd SZS2 1. zstep. zstep. rewrite (sx32_small ws) by lia.
  zstep. if_true.
  zstep. zstep. zstep.
  zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. zstep. release_frame FR2 ST2 sp. zstep.
  apply evtF_done.
  match goal with |- context [Z_to_bv 64 (?a + 112)] => replace (a + 112) with sp by lia end.
  unfold id in MU1, MU2.
  lazymatch goal with |- Q (MS _ _ _ _ _ ?mf _) =>
    assert (SZ3 : stk_shz0 psegs mf (sp - 112) 4096)
      by (unfold stk_shz0, shz0, u8ro in *; fold SSTK in SZ2 |- *; eapply bytes_at_transport; [exact SZ2| exact MU3|];
          rewrite repeat_length, NSTK; cbn [disjoint_from]; split; [lia| exact I]);
    assert (RT3 : rt_cellsA mf)
      by (apply (rt_cellsA_eq_on m2 mf RT2); intros x Hx; apply MU3; cbn [outside]; split; [lia| exact I]) end.
  rewrite <- Ec in K.
  eapply K; [ | eapply wmono_trans; [exact WMO| eapply wmono_trans; [exact WM1| exact WM2]] | exact MI2 | exact RT3 | exact ST2 | exact SZ3 | exact (conj WC2 WC2w)
            | exact WIN2 ].
  eapply munch_trans; [eapply munch_weaken; [| exact MU]|];
    [unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx; intuition lia|].
  eapply munch_trans; [eapply munch_weaken; [| exact MU1]|];
    [unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx WNR Ed; intuition lia|].
  eapply munch_trans; [eapply munch_weaken; [| exact MU2]| eapply munch_weaken; [| exact MU3]];
    unfold sub_fp; intros xx Hxx; cbn [outside] in *; clear - Hxx WNR Ed Ec CR; intuition lia.
Qed.

End Body.
