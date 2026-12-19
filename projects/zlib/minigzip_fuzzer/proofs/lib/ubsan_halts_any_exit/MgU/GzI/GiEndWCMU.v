(** * MgU.GzI.GiEndWCMU — inflateEnd's call contract on gzio_fuzzer's plain image at the cell level, with a window
(* reloc_lits: moved to the unpatched link (mgzw-r9w-ubsan) *)
      (H1d D3p, plain;        , 2026-11-02; gzio row 1 at alloc_forced_cfg)

    [GzI.IBridgeMU.iend_spec_ok] proves inflateEnd's contract for the light representation (one block, no window).
    [gie_callW] is the same contract for a state that holds a window, stated over only the cells inflateEnd reads
    ([GzI.GiEndW]) and the two blocks it frees, so that any full representation discharges R0's [iend_spec] by
    reading those cells out of its relation (H1d's D4 decides which):
    - the model action is inflateEnd's after its state check: zfree the window, then the state block, Z_OK
      ([GzI.IReal.gi_end_of] at [ii_w = Some pw]);
    - the machine: [GiEndWMU.gie_to_freeW] (the checks, up to zfree(window)), zcfree's jump to free
      ([GiCallsMU.gi_zcfree_step]), the free contract, [GiEndWMU.gie_to_free2] (up to zfree(state)), free again, then
      [GiEndWMU.gie_tailW] (strm->state = NULL, Z_OK);
    - the post: the z_stream's state word is NULL, its zalloc / zfree / opaque words as they were, and whatever the
      caller keeps ([Kx]) unchanged.
    [gie_call0] is the same with no window (window = NULL: one free, [GiEndWMU.gie_to_free0]).

    [MgU/GzI/GiEndWCMU:        , H-ubsan U5 (a) (ii), 2026-11-04.  GzI/GiEndWC ported to minigzip's UBSan image MU
     by                      (psegs -> usegs, MU's pcs and addresses, the image bound 0x42000, pc-inflate's
     MU stream relation GzI/IInstRU / IInstRUi for IInstRS / IInstRSi); hand edits for UBSan's checks are
     marked (* MU: *).  NEW.] *)

From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import SymAddr.
From Stdlib Require Import ZArith List Lia Bool Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Fpu Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import PropExec MState Mem Cells Step Arr FP Frame Tac Image.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec Require Import Monad.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzRel GzContracts GzEnvLaws GzCallees GzDeflCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzP Require GzCall.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require Import GiKitMU GiReset2MU GiEndMU GiCallsMU GiEndWMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzI Require IBridgeMU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzR Require Import GzReadCalls.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Notation wz := (Z_to_bv 64).

Ltac gw_disj := cbn [disjoint_from cells_size csize Nat.add fst snd]; repeat split; try exact I; lia.

Section EndW.
Context {St ptr DS IS Cl : Type}.
Local Notation mem := (word -> option byte).
Variable gops : gz_ops (@M St) ptr DS IS.
Variable cstack_of : gz_callee -> Z.
Variable addr : ptr -> Z.
Variable env : Cl -> St -> mem -> list (ptr * Z) -> word -> word -> Z -> Prop.
Variable frame : Cl -> St -> St -> mem -> mem -> word -> list (Z * Z) -> Prop.
Variable end_stack : Z.
(** the gz layer's free *)
Hypothesis FREE : free_spec usegs gops gzio_callee_pc_u cstack_of addr env frame.
(** the env laws *)
Hypothesis L_mi : law_mem_inv usegs env.
Hypothesis L_stk : law_stk usegs env.
Hypothesis L_sep : law_stack_sep addr env.
Hypothesis L_own : law_own_write usegs addr env frame.
Hypothesis L_push : law_push usegs addr env.
Hypothesis L_pop : law_pop usegs env.
Hypothesis L_trans : law_frame_trans frame.
Hypothesis L_mono : law_frame_mono frame.
Hypothesis L_above : law_frame_above frame.
Hypothesis L_heap : law_heap_below addr env.
Hypothesis L_img : law_heap_img addr env 0x10000 (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_lo : law_lo_img env (symaddr (((Symbols.Ubsan.Sec.s_bss + Symbols.Ubsan.Sec.Size.s_bss) + 4095) / 4096 * 4096)%Z).
Hypothesis L_sp : law_sp_bound env.
Hypothesis STK_END : 32 <= end_stack /\ 16 + cstack_of CFree <= end_stack.

(** IBridge's helpers, at this section's variables. *)
Local Notation ib_owned_bounds := (IBridgeMU.ib_owned_bounds addr env L_heap L_img).
Local Notation ib_kx_stack := (IBridgeMU.ib_kx_stack addr env L_sep).

(** inflateEnd with a window: zfree(window), zfree(state), Z_OK; the stream's state word NULL after. *)
Lemma gie_callW : forall (O : list (ptr * Z)) (S mode wlen : Z) (st pw : ptr) (opq : word) (Kx : list (Z * Z)),
  disj_all ((S + 56, S + 88) :: fp_of addr [(st, 7176); (pw, wlen)]) Kx ->
  owned_in addr O [(S, S + 112)] ->
  Forall (fun iv => S + 112 <= fst iv \/ snd iv <= S) (fp_of addr [(st, 7176); (pw, wlen)]) ->
  0 < S -> 0 < addr st -> 0 < addr pw -> 0 <= wlen -> 16180 <= mode <= 16211 ->
  S mod 8 = 0 -> addr st mod 8 = 0 -> (* MU: UBSan's two alignment traps *)
  call_contract usegs env frame GZC_INFLATEEND end_stack (O ++ [(st, 7176); (pw, wlen)])
    (mbind (gfree gops (Some pw)) (fun _ => mbind (gfree gops (Some st)) (fun _ => mret Z_OK))) [] Kx (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells usegs m (S + 56) (gie_zcells (addr st) opq)
       /\ rw_cells usegs m (addr st) [C8 (wz S); C4 (wz mode)] /\ rw_cells usegs m (addr st + 88) [C8 (wz (addr pw))]
       /\ a0 = wz S /\ kx_off addr (O ++ [(st, 7176); (pw, wlen)]) sp Kx)
    (fun rc _ m' a0' => a0' = gzw rc /\ rw_cells usegs m' (S + 56) (gie_zcells 0 opq)).
Proof.
  unfold call_contract.
  intros O S mode wlen st pw opq Kx DJ OWS SEPI S0 ST0 PW0 WL0 RM S8 A8.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV (ZQ & GA & GW & -> & KO) LOSP SP16 FRM.
  destruct STK_END as [SE1 SE2].
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB. pose proof (L_lo _ _ _ _ _ _ _ ENV) as LOI.
  destruct (ib_owned_bounds _ _ _ _ _ _ _ _ _ ENV (IBridgeMU.ib_owned_app addr O _ _ OWS)) as [S3f SLO].
  (* the two blocks lie below the free stack *)
  pose proof (L_heap _ _ _ _ _ _ _ ENV) as HB.
  unfold fp_of in HB. rewrite map_app in HB. apply Forall_app in HB. destruct HB as [_ HB].
  cbn [map fst snd] in HB. apply Forall_cons_iff in HB. destruct HB as [HBs HB].
  apply Forall_cons_iff in HB. destruct HB as [HBw _]. cbn [fst snd] in HBs, HBw.
  assert (DJs1 : disj_all [(S + 56, S + 88)] Kx).
  { unfold disj_all in DJ |- *. refine (Forall_impl _ _ DJ). intros iv [H _]. split; [exact H| exact I]. }
  assert (DJb : disj_all (fp_of addr [(st, 7176); (pw, wlen)]) Kx).
  { unfold disj_all in DJ |- *. refine (Forall_impl _ _ DJ). intros iv [_ H]. exact H. }
  assert (E16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  assert (SP16' : bv_unsigned (wz (bv_unsigned sp + -16)) mod 16 = 0) by exact (IBridgeMU.ib_sp_mod sp 1 SP16 E16).
  (* the entry, up to zfree(window) *)
  change (wz GZC_INFLATEEND) with (wz GI_INFLATEEND).
  eapply implM_evt; [exact (gie_to_freeW S (addr st) (addr pw) mode opq lo
                              ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                              STK ltac:(lia) ltac:(lia) ZQ GA GW ltac:(lia) SLO ltac:(lia) ST0 ltac:(lia) RM
                              ltac:(lia) S8 A8 MI)|].
  intros ms1 (t0' & t1' & t2' & a0' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & FR & STK1
              & MU1 & WM1 & MI1).
  eapply implM_evt; [exact (gi_zcfree_step (wz PC_GIE_RET1) (wz (bv_unsigned sp + -16)) gp tp t0' t1' t2' (wz S) s1 a0'
                              (wz (addr pw)) a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m1)|].
  intros ms2 ->.
  (* the frame pushed: a write of the free stack *)
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (O ++ [(st, 7176); (pw, wlen)])) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x [H1 _]. split; [exact H1| exact I]. }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MU1' WM1 MI1) as [_ FR01].
  pose proof (L_push c s m m1 _ sp (wz (bv_unsigned sp + -16)) tp lo ENV ltac:(rewrite E16; lia) MU1' WM1 MI1) as ENV1.
  assert (ZQ1 : rw_cells usegs m1 (S + 56) (gie_zcells (addr st) opq)).
  { eapply rw_cells_transport; [exact ZQ| exact MU1| exact WM1|]. unfold gie_zcells. gw_disj. }
  (* free(window) *)
  pose proof (FREE (O ++ [(st, 7176)]) [] pw wlen) as FC1. unfold call_contract in FC1.
  replace (O ++ [(st, 7176); (pw, wlen)]) with ((O ++ [(st, 7176)]) ++ (pw, wlen) :: []) in ENV1
    by (rewrite <- app_assoc; reflexivity).
  eapply implM_bind.
  { change (wz RMalloc_iface.RFREE_SYM) with (wz (gzio_callee_pc_u CFree)).
    eapply FC1; [exact ENV1| reflexivity| rewrite E16; lia| exact SP16'| exact FRM]. }
  intros u s1' ms3 HP. cbv beta. unfold gz_post in HP.
  destruct HP as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                  -> & FC2 & ENV2 & FR12 & KP12 & _).
  cbv beta in ENV2. rewrite app_nil_r in ENV2, KP12.
  rewrite ret_pc_even by (unfold PC_GIE_RET1; lia).
  assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
  { apply (GzCall.rw_cells_agree usegs m1 m2 _ _ FR). intros x Hx.
    apply (L_above _ _ _ _ _ _ _ x FR12); [rewrite E16; cbn [cells_size csize Nat.add] in Hx; lia| exact I]. }
  assert (ZQ2 : rw_cells usegs m2 (S + 56) (gie_zcells (addr st) opq)).
  { eapply (IBridgeMU.ib_cells_keep addr (O ++ [(st, 7176)]) S (S + 112));
      [exact (IBridgeMU.ib_owned_app addr O _ _ OWS)| lia| | exact KP12| exact ZQ1].
    unfold gie_zcells. cbn [cells_size csize Nat.add]. lia. }
  pose proof (L_stk _ _ _ _ _ _ _ ENV2) as STK2. rewrite E16 in STK2.
  pose proof (L_mi _ _ _ _ _ _ _ ENV2) as MI2.
  (* up to zfree(state) *)
  eapply implM_evt; [exact (gie_to_free2 S (addr st) opq lo ra sp gp tp u0 u1 u2 s0 s1 b0 b1 b2 b3 b4 b5 b6 b7
                              s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc2 m2
                              FR2 STK2 ltac:(lia) ltac:(lia) ZQ2 ltac:(lia) SLO ltac:(lia) MI2)|].
  intros ms4 (w0 & w1 & w2 & e0 & e2 & e3 & e4 & e5 & e6 & e7 & w3 & w4 & w5 & w6 & ->).
  eapply implM_evt; [exact (gi_zcfree_step (wz PC_GIE_RET2) (wz (bv_unsigned sp + -16)) gp tp w0 w1 w2 (wz S) s1 e0
                              (wz (addr st)) e2 e3 e4 e5 e6 e7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 w3 w4 w5 w6 F2 fc2 m2)|].
  intros ms5 ->.
  (* free(state) *)
  pose proof (FREE O [] st 7176) as FC2'. unfold call_contract in FC2'.
  eapply implM_bind.
  { change (wz RMalloc_iface.RFREE_SYM) with (wz (gzio_callee_pc_u CFree)).
    eapply FC2'; [exact ENV2| reflexivity| rewrite E16; lia| exact SP16'| exact FC2]. }
  intros u' s2' ms6 HP. cbv beta. unfold gz_post in HP.
  destruct HP as (x0 & x1 & x2 & d0 & d1 & d2 & d3 & d4 & d5 & d6 & d7 & x3 & x4 & x5 & x6 & F3 & fc3 & m3 &
                  -> & FC3 & ENV3 & FR23 & KP23 & _).
  cbv beta in ENV3. rewrite app_nil_r in ENV3, KP23.
  rewrite ret_pc_even by (unfold PC_GIE_RET2; lia).
  assert (FR3 : rw_cells usegs m3 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
  { apply (GzCall.rw_cells_agree usegs m2 m3 _ _ FR2). intros x Hx.
    apply (L_above _ _ _ _ _ _ _ x FR23); [rewrite E16; cbn [cells_size csize Nat.add] in Hx; lia| exact I]. }
  assert (ZQ3 : rw_cells usegs m3 (S + 56) (gie_zcells (addr st) opq)).
  { eapply (IBridgeMU.ib_cells_keep addr O S (S + 112)); [exact OWS| lia| | exact KP23| exact ZQ2].
    unfold gie_zcells. cbn [cells_size csize Nat.add]. lia. }
  pose proof (L_stk _ _ _ _ _ _ _ ENV3) as STK3. rewrite E16 in STK3.
  pose proof (L_mi _ _ _ _ _ _ _ ENV3) as MI3.
  pose proof (stk_of_rw_cells usegs _ _ _ FR3) as FRstk.
  assert (STKF : stk usegs m3 (bv_unsigned (wz (bv_unsigned sp + -16))) (bv_unsigned sp)).
  { rewrite E16. destruct FRstk as (X1 & X2 & X3). split; [lia|]. split; [lia|].
    intros a Ha. apply X3. cbn [cells_size csize Nat.add]. lia. }
  pose proof (L_mono _ _ _ _ _ sp _ [] [] FR12 ltac:(rewrite E16; lia) (fun x H => H)) as Fm12.
  pose proof (L_mono _ _ _ _ _ sp _ [] [] FR23 ltac:(rewrite E16; lia) (fun x H => H)) as Fm23.
  (* the tail *)
  apply implM_ret.
  eapply evt_mono; [exact (gie_tailW S (addr st) opq lo ra sp gp tp x0 x1 x2 s0 s1 d0 d1 d2 d3 d4 d5 d6 d7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 x3 x4 x5 x6 F3 fc3 m3
                             FR3 STK3 ltac:(lia) ltac:(lia) ZQ3 ltac:(lia) SLO ltac:(lia) MI3)|].
  intros ms' (y0 & y1 & y2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & y3 & y4 & y5 & y6 & m' & -> & MU' & WM' & MI' & STK'
              & ZQ').
  pose proof (L_pop _ _ _ _ _ _ _ _ _ _ _ ENV3 ENV ltac:(rewrite E16; lia) STKF) as ENVp3.
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m3 m').
  { eapply munch_weaken; [| exact MU']. intros x [H1 H2].
    destruct (IBridgeMU.ib_outside_owned addr O _ x OWS H2) as [HS _].
    cbn [outside]. repeat split; lia. }
  destruct (L_own _ _ _ _ _ _ _ _ ENVp3 MUo WM' MI') as [ENV' FRo].
  assert (DJst : disj_all [(lo, bv_unsigned sp)] Kx) by exact (ib_kx_stack _ _ _ _ _ _ _ Kx ENV KO).
  assert (KO1 : kx_off addr ((O ++ [(st, 7176)]) ++ [(pw, wlen)]) sp Kx) by (rewrite <- app_assoc; exact KO).
  assert (DJw : disj_all (fp_of addr [(pw, wlen)]) Kx).
  { unfold disj_all in DJb |- *. refine (Forall_impl _ _ DJb). intros iv H.
    cbn [fp_of map fst snd disjoint_from] in H |- *. destruct H as [_ [H _]]. split; [exact H| exact I]. }
  assert (DJs2 : disj_all [(S + 56, S + 64)] Kx).
  { unfold disj_all in DJs1 |- *. refine (Forall_impl _ _ DJs1). intros [a b] H.
    cbn [disjoint_from fst snd] in H |- *. destruct H as [H _]. split; [lia| exact I]. }
  unfold gz_post. exists y0, y1, y2, (wz 0), c1, c2, c3, c4, c5, c6, c7, y3, y4, y5, y6, F3, fc3, m'.
  split; [reflexivity|]. split; [exact FC3|]. split; [exact ENV'|].
  split; [eapply L_trans; [eapply L_trans; [eapply L_trans; [exact FR01| exact Fm12]| exact Fm23]| exact FRo]|].
  split.
  { apply (GzCall.keeps_trans usegs Kx m m1 m' (GzCall.disj_all_keeps usegs _ Kx m m1 MU1 WM1 DJst)).
    apply (GzCall.keeps_trans usegs Kx m1 m2 m').
    - apply (IBridgeMU.ib_keeps_mix addr (O ++ [(st, 7176)]) (bv_unsigned sp) Kx m1 m2);
        [exact (IBridgeMU.ib_kx_free addr (O ++ [(st, 7176)]) [(pw, wlen)] sp Kx KO1 DJw)| exact KP12|].
      intros x Hx. apply (L_above _ _ _ _ _ _ _ x FR12); [rewrite E16; lia| exact I].
    - apply (GzCall.keeps_trans usegs Kx m2 m3 m').
      + apply (IBridgeMU.ib_keeps_mix addr O (bv_unsigned sp) Kx m2 m3);
          [exact (IBridgeMU.ib_kx_free addr O [(st, 7176); (pw, wlen)] sp Kx KO DJb)| exact KP23|].
        intros x Hx. apply (L_above _ _ _ _ _ _ _ x FR23); [rewrite E16; lia| exact I].
      + exact (GzCall.disj_all_keeps usegs _ Kx m3 m' MU' WM'
                 (IBridgeMU.ib_disj_cons _ _ _ DJst (IBridgeMU.ib_disj_cons _ _ _ DJs2 (IBridgeMU.ib_disj_nil Kx)))). }
  cbv beta.
  split; [apply bv_eq; vm_compute; reflexivity| exact ZQ'].
Qed.

(** inflateEnd with no window (window = NULL): zfree(state), Z_OK; the stream's state word NULL after. *)
Lemma gie_call0 : forall (O : list (ptr * Z)) (S mode : Z) (st : ptr) (opq : word) (Kx : list (Z * Z)),
  disj_all ((S + 56, S + 88) :: fp_of addr [(st, 7176)]) Kx ->
  owned_in addr O [(S, S + 112)] ->
  Forall (fun iv => S + 112 <= fst iv \/ snd iv <= S) (fp_of addr [(st, 7176)]) ->
  0 < S -> 0 < addr st -> 16180 <= mode <= 16211 ->
  S mod 8 = 0 -> addr st mod 8 = 0 -> (* MU: UBSan's two alignment traps *)
  call_contract usegs env frame GZC_INFLATEEND end_stack (O ++ [(st, 7176)])
    (mbind (gfree gops (Some st)) (fun _ => mret Z_OK)) [] Kx (fun _ => O)
    (fun _ _ m sp a0 _ _ _ _ _ _ _ =>
       rw_cells usegs m (S + 56) (gie_zcells (addr st) opq)
       /\ rw_cells usegs m (addr st) [C8 (wz S); C4 (wz mode)] /\ rw_cells usegs m (addr st + 88) [C8 (wz 0)]
       /\ a0 = wz S /\ kx_off addr (O ++ [(st, 7176)]) sp Kx)
    (fun rc _ m' a0' => a0' = gzw rc /\ rw_cells usegs m' (S + 56) (gie_zcells 0 opq)).
Proof.
  unfold call_contract.
  intros O S mode st opq Kx DJ OWS SEPI S0 ST0 RM S8 A8.
  intros ra sp gp tp t0 t1 t2 s0 s1 a0 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m c s lo
         ENV (ZQ & GA & GW & -> & KO) LOSP SP16 FRM.
  destruct STK_END as [SE1 SE2].
  pose proof (L_stk _ _ _ _ _ _ _ ENV) as STK. pose proof (L_mi _ _ _ _ _ _ _ ENV) as MI.
  pose proof (L_sp _ _ _ _ _ _ _ ENV) as SPB. pose proof (L_lo _ _ _ _ _ _ _ ENV) as LOI.
  destruct (ib_owned_bounds _ _ _ _ _ _ _ _ _ ENV (IBridgeMU.ib_owned_app addr O _ _ OWS)) as [S3f SLO].
  pose proof (L_heap _ _ _ _ _ _ _ ENV) as HB.
  unfold fp_of in HB. rewrite map_app in HB. apply Forall_app in HB. destruct HB as [_ HB].
  cbn [map fst snd] in HB. apply Forall_cons_iff in HB. destruct HB as [HBs _]. cbn [fst snd] in HBs.
  assert (DJs1 : disj_all [(S + 56, S + 88)] Kx).
  { unfold disj_all in DJ |- *. refine (Forall_impl _ _ DJ). intros iv [H _]. split; [exact H| exact I]. }
  assert (DJb : disj_all (fp_of addr [(st, 7176)]) Kx).
  { unfold disj_all in DJ |- *. refine (Forall_impl _ _ DJ). intros iv [_ H]. exact H. }
  assert (E16 : bv_unsigned (wz (bv_unsigned sp + -16)) = bv_unsigned sp + -16) by (apply unsigned_lit; lia).
  assert (SP16' : bv_unsigned (wz (bv_unsigned sp + -16)) mod 16 = 0) by exact (IBridgeMU.ib_sp_mod sp 1 SP16 E16).
  (* the entry, up to zfree(state) *)
  change (wz GZC_INFLATEEND) with (wz GI_INFLATEEND).
  eapply implM_evt; [exact (gie_to_free0 S (addr st) mode opq lo
                              ra sp gp tp t0 t1 t2 s0 s1 a1 a2 a3 a4 a5 a6 a7 s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3 t4 t5 t6 F fc m
                              STK ltac:(lia) ltac:(lia) ZQ GA GW ltac:(lia) SLO ltac:(lia) ST0 ltac:(lia) RM S8 A8 MI)|].
  intros ms1 (t0' & t1' & t2' & a0' & a2' & a3' & a4' & a5' & a6' & a7' & t3' & t4' & t5' & t6' & m1 & -> & FR & STK1
              & MU1 & WM1 & MI1).
  eapply implM_evt; [exact (gi_zcfree_step (wz PC_GIE_RET2) (wz (bv_unsigned sp + -16)) gp tp t0' t1' t2' (wz S) s1 a0'
                              (wz (addr st)) a2' a3' a4' a5' a6' a7' s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 t3' t4' t5' t6' F fc m1)|].
  intros ms2 ->.
  assert (MU1' : munch ((lo, bv_unsigned sp) :: fp_of addr (O ++ [(st, 7176)])) m m1).
  { eapply munch_weaken; [| exact MU1]. intros x [H1 _]. split; [exact H1| exact I]. }
  destruct (L_own _ _ _ _ _ _ _ _ ENV MU1' WM1 MI1) as [_ FR01].
  pose proof (L_push c s m m1 _ sp (wz (bv_unsigned sp + -16)) tp lo ENV ltac:(rewrite E16; lia) MU1' WM1 MI1) as ENV1.
  assert (ZQ1 : rw_cells usegs m1 (S + 56) (gie_zcells (addr st) opq)).
  { eapply rw_cells_transport; [exact ZQ| exact MU1| exact WM1|]. unfold gie_zcells. gw_disj. }
  (* free(state) *)
  pose proof (FREE O [] st 7176) as FC. unfold call_contract in FC.
  eapply implM_bind.
  { change (wz RMalloc_iface.RFREE_SYM) with (wz (gzio_callee_pc_u CFree)).
    eapply FC; [exact ENV1| reflexivity| rewrite E16; lia| exact SP16'| exact FRM]. }
  intros u s1' ms3 HP. cbv beta. unfold gz_post in HP.
  destruct HP as (u0 & u1 & u2 & b0 & b1 & b2 & b3 & b4 & b5 & b6 & b7 & u3 & u4 & u5 & u6 & F2 & fc2 & m2 &
                  -> & FC2 & ENV2 & FR12 & KP12 & _).
  cbv beta in ENV2. rewrite app_nil_r in ENV2, KP12.
  rewrite ret_pc_even by (unfold PC_GIE_RET2; lia).
  assert (FR2 : rw_cells usegs m2 (bv_unsigned sp + -16) [C8 s0; C8 ra]).
  { apply (GzCall.rw_cells_agree usegs m1 m2 _ _ FR). intros x Hx.
    apply (L_above _ _ _ _ _ _ _ x FR12); [rewrite E16; cbn [cells_size csize Nat.add] in Hx; lia| exact I]. }
  assert (ZQ2 : rw_cells usegs m2 (S + 56) (gie_zcells (addr st) opq)).
  { eapply (IBridgeMU.ib_cells_keep addr O S (S + 112)); [exact OWS| lia| | exact KP12| exact ZQ1].
    unfold gie_zcells. cbn [cells_size csize Nat.add]. lia. }
  pose proof (L_stk _ _ _ _ _ _ _ ENV2) as STK2. rewrite E16 in STK2.
  pose proof (L_mi _ _ _ _ _ _ _ ENV2) as MI2.
  pose proof (stk_of_rw_cells usegs _ _ _ FR2) as FRstk.
  assert (STKF : stk usegs m2 (bv_unsigned (wz (bv_unsigned sp + -16))) (bv_unsigned sp)).
  { rewrite E16. destruct FRstk as (X1 & X2 & X3). split; [lia|]. split; [lia|].
    intros a Ha. apply X3. cbn [cells_size csize Nat.add]. lia. }
  pose proof (L_mono _ _ _ _ _ sp _ [] [] FR12 ltac:(rewrite E16; lia) (fun x H => H)) as Fm12.
  (* the tail *)
  apply implM_ret.
  eapply evt_mono; [exact (gie_tailW S (addr st) opq lo ra sp gp tp u0 u1 u2 s0 s1 b0 b1 b2 b3 b4 b5 b6 b7
                             s2 s3 s4 s5 s6 s7 s8 s9 s10 s11 u3 u4 u5 u6 F2 fc2 m2
                             FR2 STK2 ltac:(lia) ltac:(lia) ZQ2 ltac:(lia) SLO ltac:(lia) MI2)|].
  intros ms' (y0 & y1 & y2 & c1 & c2 & c3 & c4 & c5 & c6 & c7 & y3 & y4 & y5 & y6 & m' & -> & MU' & WM' & MI' & STK'
              & ZQ').
  pose proof (L_pop _ _ _ _ _ _ _ _ _ _ _ ENV2 ENV ltac:(rewrite E16; lia) STKF) as ENVp2.
  assert (MUo : munch ((lo, bv_unsigned sp) :: fp_of addr O) m2 m').
  { eapply munch_weaken; [| exact MU']. intros x [H1 H2].
    destruct (IBridgeMU.ib_outside_owned addr O _ x OWS H2) as [HS _].
    cbn [outside]. repeat split; lia. }
  destruct (L_own _ _ _ _ _ _ _ _ ENVp2 MUo WM' MI') as [ENV' FRo].
  assert (DJst : disj_all [(lo, bv_unsigned sp)] Kx) by exact (ib_kx_stack _ _ _ _ _ _ _ Kx ENV KO).
  assert (DJs2 : disj_all [(S + 56, S + 64)] Kx).
  { unfold disj_all in DJs1 |- *. refine (Forall_impl _ _ DJs1). intros [a b] H.
    cbn [disjoint_from fst snd] in H |- *. destruct H as [H _]. split; [lia| exact I]. }
  unfold gz_post. exists y0, y1, y2, (wz 0), c1, c2, c3, c4, c5, c6, c7, y3, y4, y5, y6, F2, fc2, m'.
  split; [reflexivity|]. split; [exact FC2|]. split; [exact ENV'|].
  split; [eapply L_trans; [eapply L_trans; [exact FR01| exact Fm12]| exact FRo]|].
  split.
  { apply (GzCall.keeps_trans usegs Kx m m1 m' (GzCall.disj_all_keeps usegs _ Kx m m1 MU1 WM1 DJst)).
    apply (GzCall.keeps_trans usegs Kx m1 m2 m').
    - apply (IBridgeMU.ib_keeps_mix addr O (bv_unsigned sp) Kx m1 m2);
        [exact (IBridgeMU.ib_kx_free addr O [(st, 7176)] sp Kx KO DJb)| exact KP12|].
      intros x Hx. apply (L_above _ _ _ _ _ _ _ x FR12); [rewrite E16; lia| exact I].
    - exact (GzCall.disj_all_keeps usegs _ Kx m2 m' MU' WM'
               (IBridgeMU.ib_disj_cons _ _ _ DJst (IBridgeMU.ib_disj_cons _ _ _ DJs2 (IBridgeMU.ib_disj_nil Kx)))). }
  cbv beta.
  split; [apply bv_eq; vm_compute; reflexivity| exact ZQ'].
Qed.

End EndW.
