(** * J2Top.S5Sess — G1:        's S5 session (Mg3.MgS5Sess.s5_run) is an RT session from the junk entry with the
      same codes and the same output; hence J2's top theorem in s5_run form (            , 2026-11-03)

    [PI x t u P F rest]: between calls, S5 state [x] and RT state [t] are related (M4's [dst_rel] with the earlier
    output [P]), M4 r3's invariants hold,        's [dinvq] holds, the unread input [u] is RT's [zs_in], RT has
    consumed-plus-unread [F] (the bytes fed so far), J2's RT invariant [S5JI.JI] holds, S5's total_out is the output
    so far, and at FINISH_STATE nothing is unread and every later op adds nothing.
    [post_call]: one call from a call state to [PI]; [pi_step]: from [PI] through the boundary and the call;
    [run_rel]: the induction over s5_run; [m4_sess_b]: from deflateInit2's state (g-residue's [gz_m4_entry]).
    [j2_top_s5f]: J2's top in s5_run form, from J2's junk face.

    Beyond S5Top's [J2_top_s5], two hypotheses are needed, both facts of gzio's / minigzip's write sessions:
    - [fin_tail ops]: after a Z_FINISH op, every later op adds no bytes (        09:06Z item 2: "every [extra]
      after the first Z_FINISH call is []");
    - the output bound already in J2_top_s5 also bounds total_out for M4b's premise.
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance DInit2c.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_pat Br_qz Br_qzd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS5Sess MgS5Call.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Base Chunk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require ZRepro RtSession RtGzK.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl IRelCallL0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require IRelCall IRelCallL0T.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DEmit Require DEntryGzS.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require MEntryGz DMatchDefs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2Top Require Import S5Top S5SessLem S5Step.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2Top Require S5JI.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2M3 Require M3FaceK.
Import ListNotations.
Open Scope Z_scope.

Module RS5 := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.RtSession.
Module RD5 := OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel.Deflate.

(** ** 1. The ops' shape after Z_FINISH, and the invariant *)

Fixpoint fin_tail (ops : list s5op) : Prop :=
  match ops with
  | [] => True
  | o :: os => (op_flush o = Z_FINISH -> Forall (fun o' => op_extra o' = []) os) /\ fin_tail os
  end.

Definition PI (x : deflate_state) (t : RD5.DSt) (u P F : list Z) (rest : list s5op) : Prop :=
  (exists Q, dst_rel x t P Q) /\ rt_bi t /\ em_core_bl x /\ dinvq x
  /\ u = RD5.zs_in (RD5.d_strm t) /\ bytes_ok u
  /\ RD5.zs_done (RD5.d_strm t) ++ RD5.zs_in (RD5.d_strm t) = F
  /\ S5JI.JI t F
  /\ cs_total_out (ds_strm x) = zlength (P ++ s5_out x)
  /\ (RD5.d_status t = RD5.FINISH_STATE ->
      RD5.zs_in (RD5.d_strm t) = [] /\ Forall (fun o => op_extra o = []) rest).

Lemma next_call_eq : forall t i a, RS5.next_call_rt t i a = IRelCall.next_call_rt t i a.
Proof. reflexivity. Qed.

Lemma to_rt_m3 : forall o, s5_op_ok o -> RS5.m3_op (to_rt o).
Proof.
  intros o (B & A & F). left. unfold RS5.m2_op, RS5.rt_call_ok, to_rt.
  split; [exact B|]. split; [lia|]. unfold RS5.m2_flush.
  destruct F as [F | F]; rewrite F; [left | right; right; right; right; left]; reflexivity.
Qed.

Lemma zlength_prefix : forall (a b : list Z), zlength a <= zlength (a ++ b).
Proof. intros a b. unfold zlength. rewrite length_app. lia. Qed.

Lemma skipn_all_z : forall (l : list Z), skipn (Z.to_nat (GzDefs.zlen l)) l = [].
Proof. intros l. unfold GzDefs.zlen. rewrite Nat2Z.id. apply skipn_all. Qed.

(** ** 2. One call, from its call state *)

Theorem post_call : forall x t P Q F o rest,
  let inb := RD5.zs_in (RD5.d_strm t) ++ op_extra o in
  dst_rel (DS.set_strm x (call_strm (DS.ds_strm x) inb (op_ao o))) (IRelCall.next_call_rt t inb (op_ao o))
          (P ++ s5_out x) Q ->
  rt_bi (IRelCall.next_call_rt t inb (op_ao o)) ->
  em_core_bl (DS.set_strm x (call_strm (DS.ds_strm x) inb (op_ao o))) ->
  dinvq x -> s5_op_ok o -> fin_tail (o :: rest) -> bytes_ok inb ->
  zlength inb < 2 ^ 31 ->
  RD5.zs_done (RD5.d_strm t) = Q ->
  RD5.zs_done (RD5.d_strm t) ++ RD5.zs_in (RD5.d_strm t) = F ->
  S5JI.JI t F ->
  cs_total_out (ds_strm x) = zlength (P ++ s5_out x) ->
  zlength (P ++ s5_out x) <= 4294967290 ->
  ds_status x = RD5.d_status t ->
  (RD5.d_status t = RD5.FINISH_STATE ->
   RD5.zs_in (RD5.d_strm t) = [] /\ Forall (fun o' => op_extra o' = []) (o :: rest)) ->
  exists t1, RS5.rt_op_step (to_rt o) t = RD5.DfRet (snd (s5_call x inb (op_ao o) (op_flush o))) t1
    /\ PI (fst (s5_call x inb (op_ao o) (op_flush o))) t1
          (skipn (Z.to_nat (s5_used (fst (s5_call x inb (op_ao o) (op_flush o))))) inb)
          (P ++ s5_out x) (F ++ op_extra o) rest.
Proof.
  intros x t P Q F o rest inb Hrel Hbi Hem Hq Ho Hft Hb Hn Hdn Hdi Hji Hto Hout Est Hfin.
  pose proof Ho as (Hbe & Hao & Hfl).
  assert (B3 : DS.cs_total_out (DS.ds_strm x) + op_ao o + 2 ^ 17 < 2 ^ 64) by (rewrite Hto; lia).
  destruct (call_step x t (P ++ s5_out x) Q inb (op_ao o) (op_flush o) Hrel Hbi Hem Hq Hb Hn Hao Hfl B3)
    as (t1 & Hd & Hrel2 & Hbi2 & Hem2 & Hq2 & Hun & Hdi2 & Hto2 & Hout2).
  assert (Hstep : RS5.rt_op_step (to_rt o) t = RD5.DfRet (snd (s5_call x inb (op_ao o) (op_flush o))) t1).
  { unfold RS5.rt_op_step, to_rt. rewrite next_call_eq. exact Hd. }
  exists t1. split; [exact Hstep|].
  set (r := s5_call x inb (op_ao o) (op_flush o)) in *.
  pose proof (s5_call_facts x inb (op_ao o) (op_flush o) Hq ltac:(unfold GzDefs.zlen, zlength in *; lia)
                ltac:(lia) ltac:(destruct Hfl as [-> | ->]; unfold Z_NO_FLUSH, Z_FINISH, GzDefs.Z_BLOCK; lia))
    as (_ & _ & _ & _ & _ & _ & _ & _ & Hnf & Hused).
  fold r in Hnf, Hused.
  split; [exists Q; exact Hrel2|].
  split; [exact Hbi2|]. split; [exact Hem2|]. split; [exact Hq2|].
  split; [exact Hun|].
  split; [apply bytes_ok_skipn; exact Hb|].
  split.
  { rewrite Hdi2, <- Hdn. unfold inb. rewrite app_assoc, Hdi. reflexivity. }
  split.
  { exact (S5JI.ji_keep t F (to_rt o) (snd r) t1 Hji (to_rt_m3 o Ho) Hstep). }
  split.
  { rewrite Hto2, Hto, !zlength_app. lia. }
  intros Ef1.
  assert (Es1 : ds_status (fst r) = FINISH_STATE).
  { destruct Hrel2 as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Es & _) & _).
    rewrite Es, Ef1. reflexivity. }
  destruct Hft as [Hft1 _].
  destruct (Z.eq_dec (RD5.d_status t) RD5.FINISH_STATE) as [Ef | Ef].
  - destruct (Hfin Ef) as (Ein & Hall).
    pose proof (Forall_inv Hall) as He. pose proof (Forall_inv_tail Hall) as Hrest.
    assert (Ei : inb = []) by (unfold inb; rewrite Ein, He; reflexivity).
    split; [|exact Hrest].
    rewrite <- Hun. rewrite (Hused Es1 (or_intror Ei)). rewrite Ei. reflexivity.
  - assert (Nx : ds_status x <> FINISH_STATE) by (rewrite Est; exact Ef).
    split.
    + rewrite <- Hun. rewrite (Hused Es1 (or_introl Nx)). apply skipn_all_z.
    + apply Hft1. destruct Hfl as [F0 | F1]; [|exact F1].
      exfalso. apply (Hnf Nx); [rewrite F0; unfold Z_NO_FLUSH, GzDefs.Z_FINISH; discriminate | exact Es1].
Qed.

(** ** 3. From PI through the boundary and the call *)

Theorem pi_step : forall x t u P F o rest,
  PI x t u P F (o :: rest) -> s5_op_ok o -> fin_tail (o :: rest) ->
  zlength F + zlength (op_extra o) < ZRepro.ZR_MAX_INPUT ->
  zlength (P ++ s5_out x) <= 4294967290 ->
  exists t1, RS5.rt_op_step (to_rt o) t = RD5.DfRet (snd (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o))) t1
    /\ PI (fst (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o))) t1
          (skipn (Z.to_nat (s5_used (fst (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o))))) (u ++ op_extra o))
          (P ++ s5_out x) (F ++ op_extra o) rest.
Proof.
  intros x t u P F o rest HP Ho Hft Hin Hout.
  destruct HP as ((Q & Hrel) & Hbi & Hem & Hq & Eu & Hbu & Hdi & Hji & Hto & Hfin).
  pose proof Ho as (Hbe & Hao & Hfl).
  assert (Hb : Forall (fun b => 0 <= b < 256) (u ++ op_extra o)) by exact (bytes_ok_app _ _ Hbu Hbe).
  assert (Hlen : Chunk.zlen (RD5.zs_done (RD5.d_strm t)) + Chunk.zlen (u ++ op_extra o)
                 = zlength F + zlength (op_extra o)).
  { rewrite <- Hdi, Eu. unfold Chunk.zlen, zlength. rewrite !length_app. lia. }
  assert (B1 : Chunk.zlen (RD5.zs_done (RD5.d_strm t)) + Chunk.zlen (u ++ op_extra o) < 2 ^ 32)
    by (unfold ZRepro.ZR_MAX_INPUT in Hin; lia).
  assert (B2 : RD5.zs_totalin (RD5.d_strm t) + Chunk.zlen (u ++ op_extra o) < 2 ^ 64).
  { destruct (Z.eq_dec (RD5.d_status t) RD5.FINISH_STATE) as [Ef | Ef].
    - destruct (Hfin Ef) as (Ein & Hall).
      pose proof (Forall_inv Hall) as He.
      assert (E0 : u ++ op_extra o = []) by (rewrite Eu, Ein, He; reflexivity).
      rewrite E0. change (Chunk.zlen []) with 0.
      destruct Hrel as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & _ & _ & _ & Hti & _)).
      rewrite Hti.
      pose proof Hq as ((_ & _ & _ & _ & _ & (Ht & _)) & _).
      change (0 <= DS.cs_total_in (DS.ds_strm x) < 2 ^ 64) in Ht. lia.
    - rewrite (S5JI.ji_tin t F Hji Ef).
      unfold ZRepro.ZR_MAX_INPUT in Hin. unfold Chunk.zlen in *. lia. }
  assert (B3 : DS.cs_total_out (DS.ds_strm x) + op_ao o + 2 ^ 17 < 2 ^ 64) by (rewrite Hto; lia).
  destruct (bnd_step x t P Q u (op_extra o) (op_ao o) Hrel Hbi Hem Eu Hb B1 B2 Hao B3)
    as (Hrel1 & Hbi1 & Hem1 & Hdn1).
  rewrite <- s5_out_eq in Hrel1.
  assert (Est : ds_status x = RD5.d_status t)
    by (destruct Hrel as ((_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Es & _) & _); exact Es).
  subst u.
  exact (post_call x t P _ F o rest Hrel1 Hbi1 Hem1 Hq Ho Hft Hb
           ltac:(unfold ZRepro.ZR_MAX_INPUT in Hin; unfold Chunk.zlen in Hlen; unfold zlength in *; lia)
           Hdn1 Hdi Hji Hto Hout Est Hfin).
Qed.

(** ** 4. The session *)

Theorem run_rel : forall ops x t u P F xe ue codes outs,
  PI x t u P F ops -> Forall s5_op_ok ops -> fin_tail ops ->
  zlength F + zlength (s5_fed ops) < ZRepro.ZR_MAX_INPUT ->
  zlength (P ++ s5_out x ++ outs) <= 4294967290 ->
  s5_run x u ops = (xe, ue, codes, outs) ->
  exists t', RS5.rt_run (map to_rt ops) t = Some (codes, t') /\ RD5.zs_out (RD5.d_strm t') = P ++ s5_out x ++ outs.
Proof.
  induction ops as [|o os IH]; intros x t u P F xe ue codes outs HP Hok Hft Hin Hout Hrun.
  - cbn [s5_run] in Hrun. injection Hrun as <- <- <- <-.
    exists t. split; [reflexivity|].
    destruct HP as ((Q & (_ & _ & _ & _ & _ & Hs)) & _).
    destruct Hs as (_ & _ & _ & _ & _ & _ & Hzo & _).
    rewrite Hzo, s5_out_eq, app_nil_r. reflexivity.
  - cbn [s5_run] in Hrun.
    destruct (s5_run (fst (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o)))
                (skipn (Z.to_nat (s5_used (fst (s5_call x (u ++ op_extra o) (op_ao o) (op_flush o)))))
                   (u ++ op_extra o)) os) as [[[x2 u2] cs'] out'] eqn:E.
    injection Hrun as <- <- <- <-.
    pose proof (Forall_inv Hok) as Ho. pose proof (Forall_inv_tail Hok) as Hos.
    pose proof Hft as [_ Hft2].
    assert (Hfed : s5_fed (o :: os) = op_extra o ++ s5_fed os) by reflexivity.
    rewrite Hfed, zlength_app in Hin.
    pose proof (zlength_nonneg (s5_fed os)) as Z1.
    assert (Hout1 : zlength (P ++ s5_out x) <= 4294967290).
    { eapply Z.le_trans; [|exact Hout]. rewrite app_assoc. apply zlength_prefix. }
    destruct (pi_step x t u P F o os HP Ho Hft ltac:(lia) Hout1) as (t1 & Hst & HP1).
    destruct (IH _ t1 _ _ _ x2 u2 cs' out' HP1 Hos Hft2
                ltac:(rewrite zlength_app; lia) ltac:(rewrite <- !app_assoc; exact Hout) E) as (t' & Hr' & Ho').
    exists t'. split.
    + cbn [map RS5.rt_run]. rewrite Hst, Hr'. reflexivity.
    + rewrite Ho'. rewrite <- !app_assoc. reflexivity.
Qed.

(** ** 5. From deflateInit2's state *)

Theorem m4_sess_b : forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (xe : deflate_state) (u codes outs : list Z),
  0 <= lv <= 9 -> 0 <= st <= Z_FIXED -> Forall s5_op_ok ops -> fin_tail ops ->
  s5_run (dinitG2_of Gj cs0 lv st) [] ops = (xe, u, codes, outs) ->
  zlength (s5_fed ops) < ZRepro.ZR_MAX_INPUT ->
  zlength outs <= 4294967290 ->
  exists (s0 : RD5.DSt) (k : RtGzK.Junk) (t : RD5.DSt),
    RD5.defl_new lv RB.Z_DEFLATED 31 8 st = Some s0
    /\ RS5.rt_run (map to_rt ops) (RtGzK.setD_junkk k s0) = Some (codes, t)
    /\ RD5.zs_out (RD5.d_strm t) = outs.
Proof.
  intros Gj lv st ops xe u codes outs Hlv Hst Hok Hft Hrun Hin Hout.
  assert (Hst' : 0 <= st <= 4) by (unfold Z_FIXED in Hst; lia).
  set (s0 := RD5.deflate_reset (DMatchDefs.cf_geom_s 2 lv st) 2).
  set (k := MEntryGz.jk_of (MEntryGz.dinitG2s Gj lv st)).
  exists s0, k.
  pose proof (MEntryGz.m_rt_new_gzs lv st Hlv Hst') as Hnew.
  destruct ops as [|o os].
  - cbn [s5_run] in Hrun. injection Hrun as _ _ <- <-.
    exists (RtGzK.setD_junkk k s0). split; [exact Hnew|]. split; reflexivity.
  - cbn [s5_run] in Hrun.
    set (x0 := dinitG2_of Gj cs0 lv st) in *.
    set (t0 := RtGzK.setD_junkk k s0).
    pose proof (Forall_inv Hok) as Ho. pose proof (Forall_inv_tail Hok) as Hos.
    pose proof Ho as (Hbe & Hao & Hfl).
    assert (Hfed : s5_fed (o :: os) = op_extra o ++ s5_fed os) by reflexivity.
    rewrite Hfed, zlength_app in Hin. pose proof (zlength_nonneg (s5_fed os)) as Z1.
    assert (Hcap : Chunk.zlen (op_extra o) < 67108864)
      by (unfold ZRepro.ZR_MAX_INPUT in Hin; unfold Chunk.zlen, zlength in *; lia).
    destruct (DEntryGzS.gz_m4_entry Gj lv st (op_extra o) (op_ao o) Hlv Hst' Hbe Hcap ltac:(lia))
      as (Hrel & Hbi & Hem & _ & _ & _).
    assert (Hq : dinvq x0) by exact (dinvq_init _ _ _ _ _ _ _ _ _ _ cs0 lv st Hlv Hst').
    assert (Hji : S5JI.JI t0 []) by exact (S5JI.ji_start lv st s0 k Hnew).
    assert (Ein0 : RD5.zs_in (RD5.d_strm t0) = []) by reflexivity.
    assert (Hn0 : zlength (RD5.zs_in (RD5.d_strm t0) ++ op_extra o) < 2 ^ 31)
      by (rewrite Ein0; cbn [app]; unfold ZRepro.ZR_MAX_INPUT in Hin; unfold zlength in *; lia).
    assert (Ho0 : zlength ([] ++ s5_out x0) <= 4294967290) by (vm_compute; discriminate).
    assert (Ef0 : RD5.d_status t0 = RD5.FINISH_STATE ->
                  RD5.zs_in (RD5.d_strm t0) = [] /\ Forall (fun o' => op_extra o' = []) (o :: os))
      by (intros E; vm_compute in E; discriminate E).
    destruct (post_call x0 t0 [] [] [] o os Hrel Hbi Hem Hq Ho Hft Hbe Hn0
                eq_refl eq_refl Hji eq_refl Ho0 eq_refl Ef0)
      as (t1 & Hst1 & HP1).
    destruct (s5_run (fst (s5_call x0 ([] ++ op_extra o) (op_ao o) (op_flush o)))
                (skipn (Z.to_nat (s5_used (fst (s5_call x0 ([] ++ op_extra o) (op_ao o) (op_flush o)))))
                   ([] ++ op_extra o)) os) as [[[x2 u2] cs'] out'] eqn:E.
    injection Hrun as <- <- <- <-.
    destruct (run_rel os _ t1 _ _ _ x2 u2 cs' out' HP1 Hos (proj2 Hft)
                ltac:(cbn [app]; exact Hin)
                ltac:(change (s5_out x0) with (@nil Z); cbn [app]; exact Hout) E) as (t' & Hr' & Ho').
    exists t'. split; [exact Hnew|]. split.
    + cbn [map RS5.rt_run]. rewrite Hst1, Hr'. reflexivity.
    + rewrite Ho'. reflexivity.
Qed.

(** ** 6. J2's top in s5_run form *)

Definition J2_top_s5f : Prop :=
  forall (Gj : N -> Z -> Z) (lv st : Z) (ops : list s5op) (xe : deflate_state) (u codes outs : list Z),
    0 <= lv <= 9 -> 0 <= st <= Z_FIXED ->
    Forall s5_op_ok ops -> fin_tail ops ->
    s5_run (dinitG2_of Gj cs0 lv st) [] ops = (xe, u, codes, outs) ->
    last codes Z_OK = Z_STREAM_END ->
    RC.zlen (s5_fed ops) < ZRepro.ZR_MAX_INPUT ->
    RC.zlen outs <= 4294967290 ->
    ZRepro.zr_inflate RB.Z_NO_FLUSH 31 (RC.zlen (s5_fed ops)) outs = Some (s5_fed ops).

Theorem j2_top_s5f : J2_top_s5f.
Proof.
  intros Gj lv st ops xe u codes outs Hlv Hst Hok Hft Hrun Hlast Hcap Hout.
  destruct (m4_sess_b Gj lv st ops xe u codes outs Hlv Hst Hok Hft Hrun Hcap Hout) as (s0 & k & t & Hnew & Hrt & Eo).
  rewrite <- Eo, <- rt_fed_map.
  apply (M3FaceK.m1_face_junk_closed lv 31 st s0 k (map to_rt ops) codes t eq_refl (or_intror eq_refl) Hnew
           (ops_m1 ops Hok) Hrt).
  - exact Hlast.
  - rewrite rt_fed_map. exact Hcap.
  - rewrite Eo. exact Hout.
Qed.
