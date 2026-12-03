(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import AsanCtrl.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DUA Require Import ModelA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS GzReadSzPf.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require DriverGzipTable DriverGzipSlots DriverGzipSize GzSeekDirectSZ
  GzReadKeepS GzGetsKeepS GzSeekKeepS GzSysKeep GzSysKeepW GzParamsKeepS SysReach GzEAKeep GzBufferS GzSeekM GzqM GzqS GzSizeInv
  GzWrite_m GzPut_m GzFlushM GzSetparamsM GzPrintf_m GzReadM GzReadFuel GzRdOpsM GzGetsM StrError GzErrorS ZHooksS GzOpenM GzDopenM.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsFactsS35_38 GzEaOpsD ZArmsD.
Local Open Scope Z_scope.

Module SizeRule. Definition good := DriverGzipSize.shape. End SizeRule.
#[local] Instance size_read_rule : DriverGzipTable.ReadRule := SizeRule.good.
Module Rows := DriverGzipTable.Table.

Local Ltac size_leaf := unfold SizeRule.good, DriverGzipSize.shape in *; rcl.
Lemma opened path opt : ZArmsFactsS35_38.shapeP path opt -> Rows.opq opt.
Proof.
  intros source g hit. destruct (source g hit) as (self & blk & mode & fd & start & ->).
  unfold DriverGzipTable.good, size_read_rule, SizeRule.good, DriverGzipSize.shape, SZ0, gz_opened, LOOK, GZBUFSIZE.
  destruct (gm_mode mode =? GZ_READ); cbn; split; [intros _;split;reflexivity|lia|intros _;split;reflexivity|lia].
Qed.

Lemma buffer g sz : Rows.eaR g -> Rows.eaR (snd (GzBufferS.gzbuffer_m g sz)).
Proof.
  unfold Rows.eaR,GzBufferS.gzbuffer_m. destruct (GzBufferS.gzbuffer_rc _ _ _ =? 0); [|exact (fun x=>x)].
  intros H mode. destruct (H mode) as [size0 _]. split; [exact size0|].
  cbn. unfold GzBufferS.gzbuffer_want. destruct (Z.ltb_spec 8 sz);lia.
Qed.

Lemma rewind garb g : SizeRule.good g -> pk (fun r=>SizeRule.good (snd r)) (GzSeekM.gzrewind_m (ZHooksS.hooksS garb) g).
Proof.
  intros S. unfold GzSeekM.gzrewind_m. destruct (GzSeekM.gzrewind_ok g);[|apply pk_ret;exact S].
  apply pk_bind_any. intros r. destruct (r=? -1);[apply pk_ret;exact S|].
  apply pk_bind_any. intros _. apply pk_ret. split;[apply GzSeekDirectSZ.SZ0_reset_m;apply S|].
  change (0<gz_want (gz_reset_m g)). rewrite (proj1 (GzSizeInv.gz_reset_want_size g)). apply S.
Qed.

Lemma seek_tail g pos : SizeRule.good g -> SizeRule.good (snd (GzSeekM.gz_seek_tail g pos)).
Proof. intro S. unfold GzSeekM.gz_seek_tail. destruct (gz_mode g=?GZ_READ); exact S. Qed.
Lemma seek garb g offset whence : SizeRule.good g -> pk (fun r=>SizeRule.good (snd r))
  (GzSeekM.gzseek_m (ZHooksS.hooksS garb) g offset whence).
Proof.
  intros S. unfold GzSeekM.gzseek_m,GzSeekM.gzseek64_m.
  destruct (GzSeekM.gzseek64_plan g offset whence) as [|disp pos|pos|pos].
  - apply pk_ret;exact S.
  - apply pk_bind_any. intros r. destruct (r=? -1);[apply pk_ret;exact S|].
    apply pk_bind_any. intros _. apply pk_ret. exact S.
  - eapply pk_bind;[apply rewind;exact S|]. intros [r g1] S1. cbv beta iota.
    destruct (r=? -1);apply pk_ret;[exact S1|apply seek_tail;exact S1].
  - apply pk_ret. apply seek_tail;exact S.
Qed.
Lemma direct garb g : SizeRule.good g -> pk (fun r=>SizeRule.good (snd r)) (GzqM.gzdirect_hm (ZHooksS.hooksS garb) g).
Proof.
  intros S. unfold GzqM.gzdirect_hm. eapply pk_bind with (P1:=SizeRule.good).
  - destruct (GzqS.gzdirect_looks g); [|apply pk_ret;exact S].
    eapply pk_bind; [apply look_sz;apply S|]. intros r ((Z0 & W & _) & _).
    apply pk_ret. exact (conj (GzSeekDirectSZ.SZ0_skip_have _ Z0) W).
  - intros h Sh. apply pk_ret. exact Sh.
Qed.
Lemma clearerr garb g : SizeRule.good g -> pk SizeRule.good (GzqM.gzclearerr_hm (ZHooksS.hooksS garb) g).
Proof.
  intros S. unfold GzqM.gzclearerr_hm. destruct (GzqS.gz_valid g); [|apply pk_ret;exact S].
  unfold GzqS.gz_clearerr_eof. destruct (gz_mode g=?GZ_READ);eapply pk_mono;[apply er_fr4| |apply er_fr4|];intros h H;size_leaf.
Qed.

Lemma read_result {A} g (out:A->gzst) model :
  SysReach.gz_runkeep (gz_mode g) out model ->
  (forall garb, SizeRule.good g -> pk (fun r=>SizeRule.good (out r)) (model (ZHooksS.hooksS garb))) ->
  Rows.eakeep g out model.
Proof.
  intros mode result S garb s a sx H read. rewrite (proj2 (mode garb s a sx H)) in read.
  exact (result garb (S read) s a sx H).
Qed.
Lemma write_result {A} g (model:ZHooksS.gzhooks ZHooksS.zgS -> ZIface.SM ZHooksS.zgS (A*gzst)) :
  SysReach.gz_runkeep (gz_mode g) snd model ->
  (gz_mode g=GZ_READ -> forall garb s a sx, model (ZHooksS.hooksS garb) s=Prog.MRet (a,sx) -> snd a=g) ->
  Rows.eakeep g snd model.
Proof.
  intros mode same S garb s a sx H read. rewrite (proj2 (mode garb s a sx H)) in read.
  rewrite (same read garb s a sx H). exact (S read).
Qed.

Local Ltac write_guard :=
  let M:=fresh "read" in let E:=fresh "ran" in intros M ? ? ? ? E; cbv beta in E;
  rewrite (GzEAKeep.not_write_of_read _ M) in E; cbn [negb andb orb] in E; inversion E; reflexivity.

Local Ltac read_guard model result :=
  let S:=fresh "input" in let g:=fresh "g" in let H:=fresh "ran" in let final:=fresh "final" in
  intros until g; intros S garb s a sx H final;
  destruct (Z.eqb_spec (gz_mode g) GZ_READ) as [mode|other];
  [eapply result; [apply S;exact mode|exact H]|
   unfold model in H; assert (E:(gz_mode g=?GZ_READ)=false) by (apply Z.eqb_neq;exact other);
   repeat first [rewrite E in H|progress cbn [negb] in H|match type of H with context [if ?c then _ else _] => destruct c end];
   inversion H;subst;exact (S final)].

Section SizeArms.
  Context {rc : runConstT} (resv : list (Z * Z)) (sc : Z).
  Local Notation dm := (amallocD resv).
  Local Notation ss := StrError.strerror_m.
  Theorem arm k : (k<59)%N -> Rows.KEA (DriverGzipSlots.arm resv sc k).
  Proof.
    intros K. destruct (N.le_gt_cases k 34) as [lo|hi].
    - exact (DriverGzipSlots.low resv sc Rows.eaR k lo).
    - destruct k as [|p];[lia|]. do 6 (try (destruct p as [p|p|]); try (exfalso;lia)).
      all: lazymatch goal with
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 35%N) => apply Rows.KEA_op35; intros path mode garb gh a gx H;
        apply (opened path a);exact (ZArmsFactsS35_38.open_m_shape _ path (-1) mode gh a gx H)
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 36%N) => apply Rows.KEA_op36; intros fd mode garb gh a gx H;
        apply (opened (GzDopenM.gzdopen_path fd) a);exact (ZArmsFactsS35_38.dopen_m_shape _ fd mode gh a gx H)
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 37%N) => apply Rows.KEA_op37,buffer
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 38%N) => apply Rows.KEA_op38;intros;apply write_result;
        [exact (GzParamsKeepS.gzsetparams_m_runkeep_of (fun g=>GzSysKeep.gz_runkeep_gz_zero_m ss g)
          (fun g fl=>GzSysKeep.gz_runkeep_gz_comp_m ss g fl) _ _ _)|unfold GzSetparamsM.gzsetparams_m;write_guard]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 39%N) => apply Rows.KEA_op39; intros len g;apply read_result;
        [apply GzReadKeepS.gzread_m_runkeep_rd|intros garb S; eapply pk_mono; [apply gzread_sz;apply S|intros r (Z0 & W & _);exact (conj Z0 W)]]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 40%N) => apply Rows.KEA_op40;read_guard GzRdOpsM.gzfread_m DriverGzipSize.fread
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 41%N) => apply Rows.KEA_op41;
        [read_guard GzRdOpsM.gzgetc_m DriverGzipSize.getc|
         intros g S; unfold GzRdOpsM.gzgetc_macro_m; destruct (negb (gz_have g =? 0));
         [intros garb s a sx E;inversion E;subst;exact S|revert g S;read_guard GzRdOpsM.gzgetc_m DriverGzipSize.getc]]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 42%N) => apply Rows.KEA_op42;read_guard GzRdOpsM.gzungetc_m DriverGzipSize.ungetc
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 43%N) => apply Rows.KEA_op43;intros len g;apply read_result;
        [apply GzGetsKeepS.gzgets_m_runkeep_rd|intros;apply DriverGzipSize.gets;assumption]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 44%N) => apply Rows.KEA_op44;[apply GzEaOpsD.KHS_stage|];
        intros;apply write_result;[apply GzSysKeep.gz_runkeep_gzwrite_m|unfold GzWrite_m.gzwrite_m;write_guard]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 45%N) => apply Rows.KEA_op45;[apply GzEaOpsD.KHS_stage|];
        intros;apply write_result;[apply GzSysKeepW.gz_runkeep_gzfwrite_m|unfold GzPut_m.gzfwrite_m,GzPut_m.gz_guard_w;write_guard]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 46%N) => apply Rows.KEA_op46;intros;apply write_result;
        [apply GzSysKeepW.gz_runkeep_gzputc_m|unfold GzPut_m.gzputc_m,GzPut_m.gz_guard_w;write_guard]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 47%N) => apply Rows.KEA_op47;intros;apply write_result;
        [apply GzSysKeepW.gz_runkeep_gzputs_m|unfold GzPut_m.gzputs_m,GzPut_m.gz_guard_w;write_guard]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 48%N) => apply Rows.KEA_op48;intros;apply write_result;
        [apply GzSysKeepW.gz_runkeep_gzprintf_x|unfold GzPrintf_m.gzprintf_x;
         lazymatch goal with |- context [match ?x with _ => _ end] => destruct x as [[ps r]|] end;
         unfold GzPrintf_m.gzvprintf_x;write_guard]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 49%N) => apply Rows.KEA_op49;intros;apply write_result;
        [apply GzSysKeepW.gz_runkeep_gzflush_m|unfold GzFlushM.gzflush_m;write_guard]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 50%N) => apply Rows.KEA_op50;intros;apply read_result;
        [apply GzSeekKeepS.gzseek_m_runkeep|intros garb S;now apply seek]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 51%N) => apply Rows.KEA_op51;intros;apply read_result;
        [apply GzSeekKeepS.gzrewind_m_runkeep|intros garb S;now apply rewind]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 52%N) => apply Rows.KEA_op52
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 53%N) => apply Rows.KEA_op53
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 54%N) => apply Rows.KEA_op54
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 55%N) => apply Rows.KEA_op55;intros;apply read_result;
        [apply GzSysKeepW.gz_runkeep_gzdirect_hm|intros garb S;now apply direct]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 56%N) => apply Rows.KEA_op56;intros;apply read_result;
        [apply GzSysKeepW.gz_runkeep_gzclearerr_hm|intros garb S;now apply clearerr]
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 57%N) => apply Rows.KEA_op57
      | |- Rows.KEA (DriverGzipSlots.arm _ _ 58%N) => apply Rows.KEA_op58
      end.
  Qed.
End SizeArms.
