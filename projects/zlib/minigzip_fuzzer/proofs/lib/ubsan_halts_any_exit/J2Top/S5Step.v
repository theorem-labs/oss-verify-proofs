(** * J2Top.S5Step — G1's one-call step:        's S5 call [s5_call] against RT's [deflate], through M4 r3
      (            , 2026-11-03)

    [call_step]: from the call state's M4b premises (the relation with the call installed, [rt_bi], the emitter
    invariant) and        's [dinvq], one [s5_call] is RT's [deflate] with the same code, keeps the relation and
    the invariants, and accounts for the input (unread agrees with RT's [zs_in]; done ++ unread is what was fed) and
    the output (S5's total_out grows by the call's output; RT's [zs_out] is the earlier output then this call's).
    [bnd_step]: the boundary, from a related post-call pair to the next call state (M4a r3).
    TRUST BOUNDARY: pure Gallina, image-INDEPENDENT. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Z Require Import ZIface DeflateState Deflate DeflateSafe RefDeflSafeI1.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzW Require Import DInstance.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzDA Require Import Br_pat Br_qzd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Mg3 Require Import MgS5Sess MgS5Call.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Spec.PngModel Require Chunk.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require Import IRelArr IRelDefl IRelCallL0.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge Require IRelCall IRelCallL0T.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Bridge.DMatch Require MEntry MEntryGz.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J2Top Require Import S5SessLem.
Import ListNotations.
Open Scope Z_scope.

(** ** 1. Slices of the call's input *)

Lemma slice_split_of_list : forall (inb : list Z) n a, 0 <= n -> 0 <= a -> n + a = zlength inb ->
  arr_slice (arr_of_list inb) 0 n ++ arr_slice (arr_of_list inb) n a = inb.
Proof.
  intros inb n a Hn Ha Hl.
  assert (E : inb = arr_slice (arr_of_list inb) 0 (zlength inb)) by (symmetry; apply MEntry.m_slice_of_list).
  rewrite <- Hl in E. unfold arr_slice in E |- *.
  rewrite Z2Nat.inj_add in E by lia.
  rewrite arr_slice_nat_app in E. rewrite Z2Nat.id in E by lia. cbn [Z.add] in E.
  replace (0 + n) with n in E by lia.
  symmetry. exact E.
Qed.

(** ** 2. One call *)

Definition s4 (x : DS.deflate_state) : Prop :=
  DS.ds_status x = DS.INIT_STATE \/ DS.ds_status x = DS.BUSY_STATE \/ DS.ds_status x = DS.FINISH_STATE
  \/ DS.ds_status x = DS.GZIP_STATE.

Lemma s4_of_dinvq : forall x, dinvq x -> s4 x.
Proof.
  intros x ((_ & [_ St] & _) & _). unfold s4.
  destruct St as [E | [E | E]]; rewrite E; [right; right; right | right; left | right; right; left]; reflexivity.
Qed.

Lemma dcall_wf_of : forall x inb ao, dinvq x -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2 ^ 31 ->
  0 <= ao < 2 ^ 31 -> dcall_wf (dcall (ds_strm x) inb ao).
Proof.
  intros x inb ao ((_ & _ & _ & _ & _ & Hz) & _) Hb Hn Hao.
  unfold dcall_wf, dcall. cbn [zc_strm zc_avail_out zc_input].
  split; [exact Hz|]. split; [lia|].
  rewrite zlength_map_mod. split; [unfold zlength, GzDefs.zlen in *; lia | apply bytes_okP_map_mod].
Qed.

Theorem call_step : forall (x : DS.deflate_state) (t : RD.DSt) (P Q inb : list Z) (ao flush : Z),
  dst_rel (DS.set_strm x (call_strm (DS.ds_strm x) inb ao)) (IRelCall.next_call_rt t inb ao) P Q ->
  rt_bi (IRelCall.next_call_rt t inb ao) ->
  em_core_bl (DS.set_strm x (call_strm (DS.ds_strm x) inb ao)) ->
  dinvq x -> Forall (fun b => 0 <= b < 256) inb -> zlength inb < 2 ^ 31 -> 0 < ao < 2 ^ 31 ->
  (flush = Z_NO_FLUSH \/ flush = Z_FINISH) ->
  DS.cs_total_out (DS.ds_strm x) + ao + 2 ^ 17 < 2 ^ 64 ->
  exists t', RD.deflate flush (IRelCall.next_call_rt t inb ao) = RD.DfRet (snd (s5_call x inb ao flush)) t'
    /\ dst_rel (fst (s5_call x inb ao flush)) t' P Q /\ rt_bi t'
    /\ em_core_bl (fst (s5_call x inb ao flush)) /\ dinvq (fst (s5_call x inb ao flush))
    /\ skipn (Z.to_nat (s5_used (fst (s5_call x inb ao flush)))) inb = RD.zs_in (RD.d_strm t')
    /\ RD.zs_done (RD.d_strm t') ++ RD.zs_in (RD.d_strm t') = Q ++ inb
    /\ DS.cs_total_out (DS.ds_strm (fst (s5_call x inb ao flush)))
       = DS.cs_total_out (DS.ds_strm x) + zlength (s5_out (fst (s5_call x inb ao flush)))
    /\ RD.zs_out (RD.d_strm t') = P ++ s5_out (fst (s5_call x inb ao flush)).
Proof.
  intros x t P Q inb ao flush Hrel Hbi Hem Hq Hb Hn Hao Hfl Hto.
  assert (Hfl' : 0 <= flush <= GzDefs.Z_BLOCK)
    by (destruct Hfl as [-> | ->]; unfold Z_NO_FLUSH, Z_FINISH, GzDefs.Z_BLOCK; lia).
  assert (Hst : s4 (DS.set_strm x (call_strm (DS.ds_strm x) inb ao))) by exact (s4_of_dinvq x Hq).
  assert (Hroom : 0 < DS.cs_avail_out (DS.ds_strm (DS.set_strm x (call_strm (DS.ds_strm x) inb ao))))
    by (cbn; lia).
  assert (Hroom2 : DS.cs_total_out (DS.ds_strm (DS.set_strm x (call_strm (DS.ds_strm x) inb ao)))
                   + DS.cs_avail_out (DS.ds_strm (DS.set_strm x (call_strm (DS.ds_strm x) inb ao))) + 2 ^ 17 < 2 ^ 64)
    by (cbn; lia).
  destruct (IRelCallL0T.m4b_call_r3 _ _ P Q flush Hfl Hrel Hbi Hem Hst Hroom Hroom2)
    as (code & t' & Hd & Hc & Hrel' & Hbi' & Hem').
  pose proof (s5_call_facts x inb ao flush Hq ltac:(unfold GzDefs.zlen, zlength in *; lia) ltac:(lia) Hfl')
    as (Hq' & _).
  pose proof Hq as ((HDD & _) & _).
  pose proof (s5_call_SV x inb ao flush HDD (dcall_wf_of x inb ao Hq Hb Hn ltac:(lia))
                ltac:(destruct Hfl as [-> | ->]; unfold Z_NO_FLUSH, Z_FINISH; lia)) as HV.
  rewrite <- Hc in Hd.
  exists t'.
  split; [exact Hd|]. split; [exact Hrel'|]. split; [exact Hbi'|]. split; [exact Hem'|]. split; [exact Hq'|].
  destruct Hrel' as (_ & _ & _ & _ & _ & Hs).
  change (strm_rel (fst (s5_call x inb ao flush)) t' P Q) in Hs.
  pose proof (sv_input _ _ HV) as Ei. pose proof (sv_inlen _ _ HV) as El.
  pose proof (sv_tout _ _ HV) as Eo. pose proof (sv_out _ _ HV) as Eo2. pose proof (sv_aout _ _ HV) as Ea.
  unfold call_strm, dcall in Ei, El, Eo, Eo2.
  cbn [DS.cstrm_of_call DS.cs_input DS.cs_out_rev DS.cs_avail_out DS.cs_total_out zc_input zc_avail_out zc_strm
       DS.zstrm_of_cs ZIface.zs_total_out] in Ei, El, Eo, Eo2.
  rewrite (MEntryGz.map_mod_bytes inb Hb) in Ei, El.
  rewrite arr_len_of_list in El.
  set (x' := fst (s5_call x inb ao flush)) in *.
  split.
  { exact (unread_eq inb x' t' P Q Hs Ei El). }
  split.
  { destruct Hs as (Hn0 & Ha0 & _ & _ & Hsl & Hdn & _).
    rewrite Hdn, <- Hsl, Ei, <- app_assoc.
    f_equal. apply slice_split_of_list; lia. }
  split.
  { rewrite Eo. unfold zlen. cbn [length Z.of_nat]. rewrite Z.sub_0_r.
    unfold s5_out, zlength. rewrite length_rev.
    apply wrap64_id. unfold zlen in Eo2. cbn [length Z.of_nat] in Eo2.
    pose proof (sv_tin _ _ HV) as _.
    split; [|lia].
    pose proof Hq as ((_ & _ & _ & _ & _ & (_ & Ht & _)) & _).
    unfold DS.zstrm_of_cs in Ht. cbn [ZIface.zs_total_out] in Ht. lia. }
  { destruct Hs as (_ & _ & _ & _ & _ & _ & Hout & _). rewrite Hout, s5_out_eq. reflexivity. }
Qed.

(** ** 3. The boundary *)

Theorem bnd_step : forall (x : DS.deflate_state) (t : RD.DSt) (P Q u extra : list Z) (ao : Z),
  dst_rel x t P Q -> rt_bi t -> em_core_bl x ->
  u = RD.zs_in (RD.d_strm t) -> Forall (fun b => 0 <= b < 256) (u ++ extra) ->
  Chunk.zlen (RD.zs_done (RD.d_strm t)) + Chunk.zlen (u ++ extra) < 2 ^ 32 ->
  RD.zs_totalin (RD.d_strm t) + Chunk.zlen (u ++ extra) < 2 ^ 64 ->
  0 < ao < 2 ^ 31 ->
  DS.cs_total_out (DS.ds_strm x) + ao + 2 ^ 17 < 2 ^ 64 ->
  dst_rel (DS.set_strm x (call_strm (DS.ds_strm x) (u ++ extra) ao))
          (IRelCall.next_call_rt t (u ++ extra) ao)
          (P ++ DS.cs_output (DS.ds_strm x))
          (Q ++ arr_slice (DS.cs_input (DS.ds_strm x)) 0 (DS.cs_next_in (DS.ds_strm x)))
  /\ rt_bi (IRelCall.next_call_rt t (u ++ extra) ao)
  /\ em_core_bl (DS.set_strm x (call_strm (DS.ds_strm x) (u ++ extra) ao))
  /\ RD.zs_done (RD.d_strm t) = Q ++ arr_slice (DS.cs_input (DS.ds_strm x)) 0 (DS.cs_next_in (DS.ds_strm x)).
Proof.
  intros x t P Q u extra ao Hrel Hbi Hem Eu Hb Hc1 Hc2 Hao Hto.
  pose proof (call_entry_of (DS.ds_strm x) (u ++ extra) ao Hb) as Hce.
  subst u.
  destruct (m4a_boundary_r3 x t P Q (call_strm (DS.ds_strm x) (RD.zs_in (RD.d_strm t) ++ extra) ao) extra ao
              Hrel Hbi Hce ltac:(unfold call_strm, dcall; cbn [DS.cstrm_of_call DS.cs_input];
                                 rewrite arr_len_of_list; apply zlength_nonneg) Hc1 Hc2)
    as (Hrel' & Hbi').
  split; [exact Hrel'|]. split; [exact Hbi'|].
  split.
  { destruct Hce as (_ & _ & _ & _ & _ & Hca & _ & Hct & _ & Hcd).
    apply em_core_bl_call; [exact Hem | exact Hct | exact Hcd | rewrite Hca; lia | rewrite Hca; exact Hto]. }
  { destruct Hrel as (_ & _ & _ & _ & _ & (_ & _ & _ & _ & _ & Hdn & _)). exact Hdn. }
Qed.
