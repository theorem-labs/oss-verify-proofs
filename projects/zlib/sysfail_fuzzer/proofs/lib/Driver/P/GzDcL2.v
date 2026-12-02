(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzReadM GzReadRunPf GzReadFuelSPf
  GzReadDecTurn StrError GzErrorS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface InflateState InflateHead GzHeader.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallConcP GzDcL0 GzDcL.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require Import DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import MState ZBridge SysStep RunConst Frame.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation PS := GzCallConcP.gzc_psegs.



Definition LOOP5 (f : nat) (g : gzst) (d : DS) (had : Z) (acc : list Z) : Prop :=
  GzReadFuelSPf.dm g (ZHooksS.gs0 d) had acc < Z.of_nat f
  /\ GzReadRunPf.dinv g /\ SysState.sys_wf (DslZlibS.zt_sys (DState.d_t d))
  /\ Z.of_nat (length acc) < had /\ had < 2^31.
 
Definition FINB (TB : Z) (f : nat) (had ret : Z) (acc : list Z) (g : gzst) (gh : ZHooksS.zgS) : Prop :=
  forall r ghF,
    GzReadM.gz_decomp_loop StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) f had ret acc g gh
    = Prog.MRet (r, ghF) ->
    ZHooksS.gs_tick ghF <= TB.


Definition LOOPOKc (TB : Z) (f : nat) (g : gzst) (d : DS) (had ret : Z) (acc : list Z) : Prop :=
  LOOP5 f g d had acc /\ 0 <= DState.d_alloc_n d <= TB /\ TB + 2 < 2^31 /\ FINB TB f had ret acc g (ZHooksS.gs0 d)
  /\ gz_s32 ret.

 
Lemma dm_nonneg : forall g gh had acc, GzReadRunPf.dinv g -> Z.of_nat (length acc) <= had ->
  0 <= GzReadFuelSPf.dm g gh had acc.
Proof.
  intros g gh had acc D HA. unfold GzReadFuelSPf.dm.
  pose proof (GzReadFuelSPf.qm_nonneg g gh (proj1 (proj1 D))). lia.
Qed.

Lemma loopok0 : forall TB g d had ret acc, ~ LOOPOKc TB 0 g d had ret acc.
Proof.
  intros TB g d had ret acc ((M & D & _ & HA & _) & _).
  pose proof (dm_nonneg g (ZHooksS.gs0 d) had acc D ltac:(lia)).
  cbn in M. lia.
Qed.



Lemma next_loopok : forall (f : nat) (g : gzst) (gh0 : ZHooksS.zgS) (had : Z) (acc : list Z) (rc0 : Z) (g1 : gzst)
    (gh1 : ZHooksS.zgS) (z : ZIface.zstrm) (st : InflateState.inflate_state)
    (a : (InflateState.inflate_state * ZIface.ZRet) * GzHeader.gz_header) (gh2 : ZHooksS.zgS) (d1 : DS),
  GzReadRunPf.dinv g -> SysState.sys_wf (ZHooksS.gs_sys gh0) -> Z.of_nat (length acc) <= had -> had < 2^31 ->
  GzReadFuelSPf.dm g gh0 had acc < Z.of_nat (S f) ->
  (if gz_avail_in g =? 0
   then GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) (ZHooksS.hooksS ZHooksD.G0) g
   else ZIface.sret (0, g)) gh0 = Prog.MRet ((rc0, g1), gh1) ->
  rc0 <> -1 -> gz_avail_in g1 <> 0 -> gz_strm g1 = GzInf z st ->
  InflateHead.inflate_hm InflateState.ivar_16 (ZHooksS.gh_z (ZHooksS.hooksS ZHooksD.G0)) st
    (ZIface.mkZCall (GzReadM.gz_in_bytes g1) (had - Z.of_nat (length acc)) z) ZIface.Z_NO_FLUSH GzHeader.gz_header_zero gh1
  = Prog.MRet (a, gh2) ->
  GzDcL0.drc a <> ZIface.Z_STREAM_ERROR -> GzDcL0.drc a <> ZIface.Z_NEED_DICT ->
  GzDcL0.drc a <> ZIface.Z_MEM_ERROR -> GzDcL0.drc a <> ZIface.Z_DATA_ERROR -> GzDcL0.drc a <> ZIface.Z_STREAM_END ->
  had - Z.of_nat (length (GzDcL0.dacc acc a)) <> 0 ->
  DslZlibS.zt_sys (DState.d_t d1) = ZHooksS.gs_sys gh2 ->
  LOOP5 f (GzDcL0.dg2 acc g1 a) d1 had (GzDcL0.dacc acc a).
Proof.
  intros f g gh0 had acc rc0 g1 gh1 z st [[st' zr] hd'] gh2 d1 D W HA HH DM E1 RC A1 HS E2 N1 N2 N3 N4 N5 RM ES.
  unfold GzDcL0.drc, GzDcL0.dacc in *. cbn [fst snd] in *.
  destruct (GzReadDecTurn.dl_turn ZHooksD.G0 g gh0 had acc rc0 g1 gh1 z st st' zr hd' gh2 D W HA ltac:(lia) E1 RC A1 HS
              E2 N1 N2 N3 N4 N5 RM) as (DM2 & D2 & HA2 & W2).
  unfold LOOP5.
  rewrite (GzReadDecTurn.dm_sys (GzDcL0.dg2 acc g1 ((st', zr), hd')) gh2 (ZHooksS.gs0 d1) had
             (acc ++ ZIface.zr_output zr) ltac:(cbn [ZHooksS.gs0 ZHooksS.gs_sys]; exact ES)).
  unfold GzDcL0.dg2, GzDcL0.dacc. cbn [fst snd].
  rewrite ES. rewrite Nat2Z.inj_succ in DM.
  split; [lia|]. split; [exact D2|]. split; [exact W2|]. split; [lia| exact HH].
Qed.

 
Lemma avail_rc : forall (hk : ZHooksS.gzhooks ZHooksS.zgS) g gh rc0 g1 gh',
  GzReadM.gz_avail_m StrError.strerror_m (@GzErrorS.gz_error_h) hk g gh = Prog.MRet ((rc0, g1), gh') ->
  rc0 = -1 \/ rc0 = 0.
Proof.
  intros hk g gh rc0 g1 gh' E. unfold GzReadM.gz_avail_m in E.
  destruct (negb ((gz_err g =? ZIface.Z_OK) || (gz_err g =? ZIface.Z_BUF_ERROR))).
  { unfold ZIface.sret in E. injection E as <- _ _. left; reflexivity. }
  destruct (negb (gz_eof g =? 0)).
  { unfold ZIface.sret in E. injection E as <- _ _. right; reflexivity. }
  destruct (gz_in g) as [[bi ii]|].
  2:{ unfold ZIface.sret in E. injection E as <- _ _. right; reflexivity. }
  unfold ZIface.sbind in E.
  destruct (GzReadM.gz_load_m StrError.strerror_m (@GzErrorS.gz_error_h) hk _ _ gh); cbn in E; try discriminate.
  match goal with x : (_ * list Z * gzst * ZHooksS.zgS)%type |- _ => destruct x as [[[r bytes] g2] gh2] end.
  cbn in E. destruct (r =? -1); unfold ZIface.sret in E; injection E as <- _ _; [left| right]; reflexivity.
Qed.

Section DInd.
  Context {rc : runConstT}.
  Variable tgt : GzReadM.gz_target.
  Variable p : Z.
  Variables (spk gp tp s10 s11 : word).
  Variable Q : Z -> (Z * list Z * gzst) * DS -> PState -> machine_state -> Prop.
  Variable INVX : mem -> PState -> DS -> list block -> bv 32 -> gzst -> Z -> list Z -> Prop.

   
  Definition HEADT (f : nat) (LOOPOK : gzst -> DS -> Z -> Z -> list Z -> Prop) : Prop :=
    forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
           (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
      INVX m st d LBL fc g had acc -> LOOPOK g d had ret acc ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzDcL.dprog tgt f had ret acc g) d) st (Q had)
        (GzDcL.head_ms p spk gp tp s10 s11 had ret ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 88).

   
  Definition STEPT : Prop :=
    forall (f : nat) (LOOPOK : gzst -> DS -> Z -> Z -> list Z -> Prop), HEADT f LOOPOK ->
    forall (had ret : Z) (acc : list Z) (g : gzst) (m : mem) (st : PState) (d : DS) (LBL : list block) (fc : bv 32)
           (ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 : word) (F : bvmap 5 word),
      INVX m st d LBL fc g had acc ->
      (if gz_avail_in g =? 0 then GzDcL.AOK tgt f LOOPOK had ret acc g (ZHooksS.gs0 d)
       else 0 < gz_avail_in g < 2^31 /\ GzDcL.IOK tgt f LOOPOK had ret acc g (ZHooksS.gs0 d)) ->
      implM PS (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 (GzDcL.dprogS tgt f had ret acc g) d) st (Q had)
        (GzDcL.head_ms p spk gp tp s10 s11 had ret ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F fc m 88).

   
  Definition MODELT : Prop :=
    forall (TB : Z) (f : nat) (had ret : Z) (acc : list Z) (g : gzst) (d : DS),
      LOOPOKc TB (S f) g d had ret acc ->
      if gz_avail_in g =? 0 then GzDcL.AOK tgt f (LOOPOKc TB f) had ret acc g (ZHooksS.gs0 d)
      else 0 < gz_avail_in g < 2^31 /\ GzDcL.IOK tgt f (LOOPOKc TB f) had ret acc g (ZHooksS.gs0 d).

   
  Lemma dloop_all : STEPT -> MODELT -> forall TB f, HEADT f (LOOPOKc TB f).
  Proof.
    intros STEP MODEL TB f. induction f as [|f IH].
    - intros had ret acc g m st d LBL fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV LOK.
      exfalso. exact (loopok0 TB g d had ret acc LOK).
    - intros had ret acc g m st d LBL fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV LOK.
      exact (STEP f (LOOPOKc TB f) IH had ret acc g m st d LBL fc ra t0 t1 t2 a0 a1 a2 a3 a4 a5 a6 a7 t3 t4 t5 t6 F INV
               (MODEL TB f had ret acc g d LOK)).
  Qed.
End DInd.

 
Definition step_of_head {rc : runConstT} tgt p HPB spk gp tp s10 s11 Q INVX KEXIT LB lo B GZERROR_STACK_S GZERR
    HX_err HX_post_err HX_cells HX_junkw HX_lit HX_mw HX_req HX_junkr HX_junk0 HX_infl INFLRUN HX_avail HX_tab HX_lit4
    HX_errw HX_errr
    : STEPT tgt p spk gp tp s10 s11 Q INVX :=
  fun f LOOPOK HLOOP =>
    @GzDcL.L_head rc tgt p HPB spk gp tp s10 s11 f Q INVX LOOPOK HLOOP KEXIT LB lo B GZERROR_STACK_S GZERR
      HX_err HX_post_err HX_cells HX_junkw HX_lit HX_mw HX_req HX_junkr HX_junk0 HX_infl INFLRUN HX_avail HX_tab HX_lit4
      HX_errw HX_errr.
