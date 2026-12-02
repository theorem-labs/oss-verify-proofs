(* SPDX-License-Identifier: MIT *)
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Common.Dsl Require DslBytes DslState DslRun.
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface DeflateState InflateState Prog.
Import -(notations) ZIface DeflateState InflateState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzStateS DslZlibS.
Import -(notations) DslZlibS.
From Stdlib Require Import ZArith NArith List Lia Bool.
From Stdlib Require Import Permutation.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image ZBridge Walk Arr Cells Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import Prelim Monad Stdio.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require LibBlkMap GzRunFacts GzRunS ZHooksS GzqS GzqM GzqLeaf GzSeekM GzSeekRun.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState SysStateBody GzRdErrno GzWrErrno.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require OIdef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS_proof.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.Arms Require ArmsGz4951S.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf Require SA_A50_walk.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).

 
 
 
Lemma cs_mapC8_50 : forall l : list word, cells_size (map C8 l) = (8 * length l)%nat.
Proof. induction l as [|w l IH]; [reflexivity| cbn [map cells_size csize length]; rewrite IH; lia]. Qed.

 
Definition seek_out50 (g : GzStateS.gzst) (off wh : Z) (g' : GzStateS.gzst) : Prop :=
  g' = g
  \/ (exists disp pos, GzSeekM.gzseek64_plan g off wh = GzSeekM.SkCopy disp pos /\ g' = GzSeekM.gz_seek_copy g pos)
  \/ (exists pos, GzSeekM.gzseek64_plan g off wh = GzSeekM.SkTail pos /\ g' = snd (GzSeekM.gz_seek_tail g pos))
  \/ (exists pos, GzSeekM.gzseek64_plan g off wh = GzSeekM.SkBack pos
                  /\ g' = snd (GzSeekM.gz_seek_tail (GzStateS.gz_reset_m g) pos)).

Lemma rewind_out50 : forall {G} (hk : ZHooksS.gzhooks G) g gs a gs',
  GzSeekM.gzrewind_m hk g gs = Prog.MRet (a, gs') ->
  (fst a = -1 /\ snd a = g) \/ (fst a <> -1 /\ snd a = GzStateS.gz_reset_m g).
Proof.
  intros G hk g gs a gs' E. unfold GzSeekM.gzrewind_m in E.
  destruct (GzSeekM.gzrewind_ok g).
  - unfold ZIface.sbind in E.
    match type of E with Prog.mbind ?X _ = _ => destruct X as [[r gs1]|bs k1|cc|k1] eqn:E1 end;
      cbn [Prog.mbind fst snd] in E; try discriminate.
    destruct (r =? -1).
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. left. split; reflexivity.
    + unfold ZIface.sbind in E.
      match type of E with Prog.mbind ?X _ = _ => destruct X as [[u gs2]|bs k1|cc|k1] eqn:E2 end;
        cbn [Prog.mbind fst snd] in E; try discriminate.
      unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. right. split; [discriminate| reflexivity].
  - unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. left. split; reflexivity.
Qed.

Lemma seek_out_run50 : forall {G} (hk : ZHooksS.gzhooks G) g off wh gs a gs',
  GzSeekM.gzseek_m hk g off wh gs = Prog.MRet (a, gs') -> seek_out50 g off wh (snd a).
Proof.
  intros G hk g off wh gs a gs' E. unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m in E. unfold seek_out50.
  destruct (GzSeekM.gzseek64_plan g off wh) as [|disp pos|pos|pos] eqn:PL.
  - unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. left. reflexivity.
  - unfold ZIface.sbind in E.
    match type of E with Prog.mbind ?X _ = _ => destruct X as [[r gs1]|bs k1|cc|k1] eqn:E1 end;
      cbn [Prog.mbind fst snd] in E; try discriminate.
    destruct (r =? -1).
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. left. reflexivity.
    + unfold ZIface.sbind in E.
      match type of E with Prog.mbind ?X _ = _ => destruct X as [[u gs2]|bs k1|cc|k1] eqn:E2 end;
        cbn [Prog.mbind fst snd] in E; try discriminate.
      unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. right; left. exists disp, pos. split; reflexivity.
  -  
    unfold ZIface.sbind in E.
    match type of E with Prog.mbind ?X _ = _ => destruct X as [[[rr g1] gs1]|bs k1|cc|k1] eqn:E1 end;
      cbn [Prog.mbind fst snd] in E; try discriminate.
    pose proof (rewind_out50 hk g gs (rr, g1) gs1 E1) as RW. cbn [fst snd] in RW. cbv beta iota in E.
    destruct (rr =? -1) eqn:RR.
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. cbn [snd]. left.
      destruct RW as [[_ ->]|[NE _]]; [reflexivity| apply Z.eqb_eq in RR; contradiction].
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. right; right; right. exists pos. split; [reflexivity|].
      destruct RW as [[E0 _]|[_ ->]]; [apply Z.eqb_neq in RR; contradiction| reflexivity].
  -  
    unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. right; right; left. exists pos. split; reflexivity.
Qed.

 
Lemma seek_copy_f50 : forall g p, GzStateS.gz_pos (GzSeekM.gz_seek_copy g p) = p /\ GzStateS.gz_have (GzSeekM.gz_seek_copy g p) = 0
  /\ GzStateS.gz_skip (GzSeekM.gz_seek_copy g p) = 0.
Proof. intros g p. destruct g; repeat split; reflexivity. Qed.
Lemma seek_skip_f50 : forall g h nx p s, GzStateS.gz_pos (GzSeekM.gz_seek_skip g h nx p s) = p
  /\ GzStateS.gz_have (GzSeekM.gz_seek_skip g h nx p s) = h /\ GzStateS.gz_skip (GzSeekM.gz_seek_skip g h nx p s) = s.
Proof. intros. destruct g; repeat split; reflexivity. Qed.
Lemma reset_f50 : forall g, GzStateS.gz_pos (GzStateS.gz_reset_m g) = 0 /\ GzStateS.gz_have (GzStateS.gz_reset_m g) = 0
  /\ GzStateS.gz_mode (GzStateS.gz_reset_m g) = GzStateS.gz_mode g.
Proof. intros g. destruct g; repeat split; reflexivity. Qed.

 
Definition p0_50 (g : GzStateS.gzst) (wh : Z) : Z :=
  if wh =? SysState.SEEK_SET then 0 else GzStateS.gz_pos g + (if GzStateS.gz_past g =? 0 then GzStateS.gz_skip g else 0).

 
Lemma plan_z_ok50 : forall g off wh p, GzSeekM.gzseek64_plan_z g off wh = p -> p <> GzSeekM.SkRefuse ->
  (GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE)
  /\ ~ (0 < p0_50 g wh /\ GzSeekM.GZ_OFF_MAX - p0_50 g wh < off) /\ - p0_50 g wh <= off
  /\ match p with
     | GzSeekM.SkCopy _ pos => pos = p0_50 g wh + off /\ GzStateS.gz_mode g = GzStateS.GZ_READ
     | GzSeekM.SkTail pos => pos = p0_50 g wh + off /\ GzStateS.gz_pos g <= pos
     | GzSeekM.SkBack pos => pos = p0_50 g wh + off /\ pos < GzStateS.gz_pos g /\ GzStateS.gz_mode g = GzStateS.GZ_READ
     | GzSeekM.SkRefuse => True
     end.
Proof.
  intros g off wh p E NR. unfold GzSeekM.gzseek64_plan_z in E. cbv zeta in E. fold (p0_50 g wh) in E. revert E.
  destruct ((GzStateS.gz_mode g =? GzStateS.GZ_READ) || (GzStateS.gz_mode g =? GzStateS.GZ_WRITE)) eqn:V0; cbn [negb];
    [| intros <-; contradiction].
  destruct ((GzStateS.gz_err g =? GzStateS.Z_OK) || (GzStateS.gz_err g =? GzSeekM.Z_BUF_ERROR)); cbn [negb];
    [| intros <-; contradiction].
  destruct ((wh =? SysState.SEEK_SET) || (wh =? SysState.SEEK_CUR)); cbn [negb]; [| intros <-; contradiction].
  destruct ((0 <? p0_50 g wh) && (GzSeekM.GZ_OFF_MAX - p0_50 g wh <? off)) eqn:G1; [intros <-; contradiction|].
  destruct (off <? - p0_50 g wh) eqn:G2; [intros <-; contradiction|].
  destruct ((GzStateS.gz_pos g <? 0) && (GzSeekM.GZ_OFF_MAX + GzStateS.gz_pos g <? p0_50 g wh + off)); [intros <-; contradiction|].
  apply orb_true_iff in V0.
  assert (MV : GzStateS.gz_mode g = GzStateS.GZ_READ \/ GzStateS.gz_mode g = GzStateS.GZ_WRITE)
    by (destruct V0 as [V|V]; apply Z.eqb_eq in V; [left|right]; exact V).
  assert (R1 : ~ (0 < p0_50 g wh /\ GzSeekM.GZ_OFF_MAX - p0_50 g wh < off)).
  { intros (A & B). apply Bool.andb_false_iff in G1. destruct G1 as [G|G]; apply Z.ltb_ge in G; lia. }
  apply Z.ltb_ge in G2.
  destruct ((GzStateS.gz_mode g =? GzStateS.GZ_READ) && (GzStateS.gz_how g =? GzStateS.COPY)) eqn:G5.
  - intros <-. apply andb_prop in G5 as [M _]. apply Z.eqb_eq in M. cbv iota beta.
    split; [exact MV|]. split; [exact R1|]. split; [lia|]. split; [reflexivity| exact M].
  - destruct (p0_50 g wh + off <? GzStateS.gz_pos g) eqn:G4.
    + destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ) eqn:M; [| intros <-; contradiction].
      intros <-. apply Z.ltb_lt in G4. apply Z.eqb_eq in M. cbv iota beta.
      split; [exact MV|]. split; [exact R1|]. split; [lia|]. split; [reflexivity|]. split; [exact G4| exact M].
    + intros <-. apply Z.ltb_ge in G4. cbv iota beta.
      split; [exact MV|]. split; [exact R1|]. split; [lia|]. split; [reflexivity| exact G4].
Qed.



Lemma seek_grow50 : forall g off wh g' s,
  0 <= s <= 65535 -> GzBoundS.gz_runU s g -> 0 <= GzStateS.gz_have g < 2^32 ->
  (GzStateS.gz_mode g = GzStateS.GZ_WRITE -> GzStateS.gz_have g = 0) ->
  -2^63 <= off < 2^63 ->
  (off <= 2^20 \/ (off = GzSeekM.GZ_OFF_MAX /\ wh = SysState.SEEK_CUR /\ 0 < GzqS.gztell_m g)) ->
  seek_out50 g off wh g' ->
  GzBoundS.gz_lowU g' /\ GzBoundS.gz_sum g' <= GzBoundS.gz_sum g + GzBoundS.GZ_STEP.
Proof.
  intros g off wh g' s SR RU HV WH0 OR OC SO.
  destruct RU as ((SK & PH) & SUM). unfold GzBoundS.gz_lowU, GzBoundS.gz_sum, GzBoundS.GZ_STEP in *.
  assert (SUMB : GzStateS.gz_pos g + GzStateS.gz_skip g + GzStateS.gz_have g <= 2^37) by nia.
  assert (PR : -2^32 <= GzStateS.gz_pos g <= 2^62) by lia.
  assert (KR : 0 <= GzStateS.gz_skip g < 2^62) by lia.
  assert (HP0 : p0_50 g wh <= Z.max 0 (GzStateS.gz_pos g + GzStateS.gz_skip g)).
  { unfold p0_50. destruct (wh =? SysState.SEEK_SET); [lia|]. destruct (GzStateS.gz_past g =? 0); lia. }
  assert (OFC : forall p, GzSeekM.gzseek64_plan_z g off wh = p -> p <> GzSeekM.SkRefuse -> off <= 2^20).
  { intros p E NR. destruct OC as [OC|(EO & EW & TP)]; [exact OC|]. exfalso.
    pose proof (plan_z_ok50 g off wh p E NR) as (_ & R1 & _).
    assert (TV : GzqS.gztell_m g = p0_50 g wh).
    { pose proof TP as TP1. unfold GzqS.gztell_m in TP1 |- *. unfold p0_50. rewrite EW.
      change (SysState.SEEK_CUR =? SysState.SEEK_SET) with false. cbv iota.
      destruct (GzqS.gz_valid g); [| lia].
      apply GzSeekM.s64_id. destruct (GzStateS.gz_past g =? 0); lia. }
    apply R1. rewrite TV in TP. split; [exact TP|]. rewrite EO. unfold GzSeekM.GZ_OFF_MAX. lia. }
  destruct SO as [->|[(disp & pos & PL & ->)|[(pos & PL & ->)|(pos & PL & ->)]]].
  - split; [split; assumption| lia].
  -  
    rewrite (GzSeekM.gzseek64_plan_nowrap g off wh PR KR HV OR) in PL.
    pose proof (OFC _ PL ltac:(discriminate)) as OF.
    destruct (plan_z_ok50 g off wh _ PL ltac:(discriminate)) as (MV & R1 & R2 & EP & _).
    pose proof (seek_copy_f50 g pos) as (E1 & E2 & E3). rewrite E1, E2, E3. split; [lia| lia].
  -  
    rewrite (GzSeekM.gzseek64_plan_nowrap g off wh PR KR HV OR) in PL.
    pose proof (OFC _ PL ltac:(discriminate)) as OF.
    pose proof (GzSeekM.gzseek64_plan_z_pos g off wh pos PR KR OR (or_introl PL)) as (PO1 & PO2).
    destruct (plan_z_ok50 g off wh _ PL ltac:(discriminate)) as (MV & R1 & R2 & EP & PG).
    rewrite (GzSeekM.gz_seek_tail_nowrap g pos PR HV PG (proj2 PO1) PO2).
    unfold GzSeekM.gz_seek_tail_z. cbv zeta.
    destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ) eqn:MR.
    + destruct (GzStateS.gz_have g >? pos - GzStateS.gz_pos g) eqn:HG; cbn [snd].
      * pose proof (seek_skip_f50 g (GzStateS.gz_have g - (pos - GzStateS.gz_pos g)) (GzStateS.gz_next g + (pos - GzStateS.gz_pos g))
                      (GzStateS.gz_pos g + (pos - GzStateS.gz_pos g)) (pos - GzStateS.gz_pos g - (pos - GzStateS.gz_pos g)))
          as (E1 & E2 & E3).
        rewrite E1, E2, E3. apply Z.gtb_lt in HG. split; [lia| lia].
      * pose proof (seek_skip_f50 g (GzStateS.gz_have g - GzStateS.gz_have g) (GzStateS.gz_next g + GzStateS.gz_have g)
                      (GzStateS.gz_pos g + GzStateS.gz_have g) (pos - GzStateS.gz_pos g - GzStateS.gz_have g))
          as (E1 & E2 & E3).
        rewrite E1, E2, E3. rewrite Z.gtb_ltb in HG. apply Z.ltb_ge in HG. split; [lia| lia].
    + cbn [snd].
      assert (HW : GzStateS.gz_have g = 0).
      { apply WH0. destruct MV as [M|M]; [rewrite M in MR; discriminate MR| exact M]. }
      pose proof (seek_skip_f50 g (GzStateS.gz_have g) (GzStateS.gz_next g) (GzStateS.gz_pos g) (pos - GzStateS.gz_pos g))
        as (E1 & E2 & E3).
      rewrite E1, E2, E3. split; [lia| lia].
  -  
    rewrite (GzSeekM.gzseek64_plan_nowrap g off wh PR KR HV OR) in PL.
    pose proof (GzSeekM.gzseek64_plan_z_pos g off wh pos PR KR OR (or_intror PL)) as (PO1 & PO2).
    destruct (plan_z_ok50 g off wh _ PL ltac:(discriminate)) as (MV & R1 & R2 & EP & PLT & MRD).
    pose proof (reset_f50 g) as (Q1 & Q2 & Q3).
    rewrite (GzSeekM.gz_seek_tail_nowrap (GzStateS.gz_reset_m g) pos ltac:(rewrite Q1; lia) ltac:(rewrite Q2; lia)
               ltac:(rewrite Q1; lia) (proj2 PO1) ltac:(rewrite Q1; unfold GzSeekM.GZ_OFF_MAX in *; lia)).
    unfold GzSeekM.gz_seek_tail_z. cbv zeta. rewrite Q3, MRD, Q1, Q2. cbn [Z.eqb Pos.eqb].
    replace (0 >? pos - 0) with false by (rewrite Z.gtb_ltb; symmetry; apply Z.ltb_ge; lia). cbn [snd].
    pose proof (seek_skip_f50 (GzStateS.gz_reset_m g) (0 - 0) (GzStateS.gz_next (GzStateS.gz_reset_m g) + 0) (0 + 0) (pos - 0 - 0))
      as (E1 & E2 & E3).
    rewrite E1, E2, E3. split; [lia| lia].
Qed.

 
Lemma seek_mode50 : forall g off wh g', seek_out50 g off wh g' -> GzStateS.gz_mode g' = GzStateS.gz_mode g.
Proof.
  intros g off wh g' [->|[(d & p & _ & ->)|[(p & _ & ->)|(p & _ & ->)]]]; [reflexivity| reflexivity| |].
  - unfold GzSeekM.gz_seek_tail. destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); reflexivity.
  - pose proof (reset_f50 g) as (_ & _ & M). rewrite <- M.
    unfold GzSeekM.gz_seek_tail. destruct (GzStateS.gz_mode (GzStateS.gz_reset_m g) =? GzStateS.GZ_READ); reflexivity.
Qed.

 
Lemma tail_fst50 : forall g p, fst (GzSeekM.gz_seek_tail g p) = p.
Proof. intros g p. unfold GzSeekM.gz_seek_tail. destruct (GzStateS.gz_mode g =? GzStateS.GZ_READ); reflexivity. Qed.

Lemma plan_pos50 : forall g off wh p,
  (exists d, GzSeekM.gzseek64_plan g off wh = GzSeekM.SkCopy d p) \/ GzSeekM.gzseek64_plan g off wh = GzSeekM.SkTail p
  \/ GzSeekM.gzseek64_plan g off wh = GzSeekM.SkBack p -> -2^63 <= p < 2^63.
Proof.
  intros g off wh p H. unfold GzSeekM.gzseek64_plan in H. cbv zeta in H. revert H.
  repeat match goal with |- context [if ?c then _ else _] => destruct c end;
    intros [(d & H)|[H|H]]; try discriminate H;
    injection H; intros; subst; apply SysStateBody.s64_range.
Qed.

Lemma seek_rc50 : forall {G} (hk : ZHooksS.gzhooks G) g off wh gs a gs',
  GzSeekM.gzseek_m hk g off wh gs = Prog.MRet (a, gs') -> -2^63 <= fst a < 2^63.
Proof.
  intros G hk g off wh gs a gs' E. unfold GzSeekM.gzseek_m, GzSeekM.gzseek64_m in E.
  destruct (GzSeekM.gzseek64_plan g off wh) as [|disp pos|pos|pos] eqn:PL.
  - unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. cbn. lia.
  - unfold ZIface.sbind in E.
    match type of E with Prog.mbind ?X _ = _ => destruct X as [[r gs1]|bs k1|cc|k1] eqn:E1 end;
      cbn [Prog.mbind fst snd] in E; try discriminate.
    destruct (r =? -1).
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. cbn. lia.
    + unfold ZIface.sbind in E.
      match type of E with Prog.mbind ?X _ = _ => destruct X as [[u gs2]|bs k1|cc|k1] eqn:E2 end;
        cbn [Prog.mbind fst snd] in E; try discriminate.
      unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. cbn [fst].
      exact (plan_pos50 g off wh pos (or_introl (ex_intro _ disp PL))).
  - unfold ZIface.sbind in E.
    match type of E with Prog.mbind ?X _ = _ => destruct X as [[[rr g1] gs1]|bs k1|cc|k1] eqn:E1 end;
      cbn [Prog.mbind fst snd] in E; try discriminate.
    cbv beta iota in E. destruct (rr =? -1).
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. cbn. lia.
    + unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. rewrite tail_fst50.
      exact (plan_pos50 g off wh pos (or_intror (or_intror PL))).
  - unfold ZIface.sret in E. cbv beta iota in E. injection E as <- _. rewrite tail_fst50.
    exact (plan_pos50 g off wh pos (or_intror (or_introl PL))).
Qed.

 
Lemma off_cases50 : forall hn wh ofs mag tell, 0 <= mag < 65536 ->
  -2^63 <= ArmsGz4951S.gz_seek_off hn wh ofs mag tell < 2^63
  /\ (ArmsGz4951S.gz_seek_off hn wh ofs mag tell <= 2^20
      \/ (ArmsGz4951S.gz_seek_off hn wh ofs mag tell = GzSeekM.GZ_OFF_MAX /\ wh = SysState.SEEK_CUR /\ 0 < tell)).
Proof.
  intros hn wh ofs mag tell MG. unfold ArmsGz4951S.gz_seek_off. cbv zeta.
  generalize (if (hn =? DslZlibS.GZ_W) && (4 <=? ofs)%N then (ofs - 4)%N else ofs) as n. intros n.
  unfold ArmsGz4951S.LLONG_MIN, ArmsGz4951S.LLONG_MAX, GzSeekM.GZ_OFF_MAX.
  destruct ((wh =? SysState.SEEK_CUR) && (0 <? tell)) eqn:C.
  all: try (apply andb_prop in C as [C1 C2]; apply Z.eqb_eq in C1; apply Z.ltb_lt in C2).
  all: destruct n as [|[p|p|]]; [| destruct p as [p|p|] | destruct p as [p|[p|p|]|] |]; cbn.
  all: first [ (split; [lia| left; lia]) | (split; [lia| right; lia]) ].
Qed.

 
 
 
 
Lemma wh50A : forall b, 0 <= b < 256 -> Z.of_N (Z.to_N b mod 4) = b mod 4.
Proof. intros b B. rewrite N2Z.inj_mod, Z2N.id by lia. reflexivity. Qed.

 
Lemma wh50A_land : forall b, 0 <= b < 256 -> b mod 4 = Z.land b 3.
Proof. intros b B. change 3 with (Z.ones 2). rewrite Z.land_ones by lia. reflexivity. Qed.

 
Lemma os50A : forall b hn, 0 <= b < 256 ->
  (if (hn =? DslZlibS.GZ_W) && (4 <=? Z.to_N b mod 6)%N then (Z.to_N b mod 6 - 4)%N else (Z.to_N b mod 6)%N)
  = Z.to_N (OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_walk.sa50_os (b mod 6) (if hn =? 2 then 1 else 0)).
Proof.
  intros b hn B. change DslZlibS.GZ_W with 2.
  unfold OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Pf.SA_A50_walk.sa50_os.
  assert (E6 : (Z.to_N b mod 6)%N = Z.to_N (b mod 6)).
  { pose proof (Z.mod_pos_bound b 6 ltac:(lia)) as R. apply N2Z.inj. rewrite N2Z.inj_mod. rewrite !Z2N.id by lia.
    reflexivity. }
  pose proof (Z.mod_pos_bound b 6 ltac:(lia)) as R6.
  rewrite E6. set (c6 := b mod 6) in *. clearbody c6.
  destruct (hn =? 2).
  - change (1 =? 1) with true. cbn [andb].
    destruct (Z.leb_spec 4 c6) as [H4|H4].
    + replace (4 <=? Z.to_N c6)%N with true by (symmetry; apply N.leb_le; lia). lia.
    + replace (4 <=? Z.to_N c6)%N with false by (symmetry; apply N.leb_gt; lia). reflexivity.
  - change (0 =? 1) with false. cbn [andb]. reflexivity.
Qed.
