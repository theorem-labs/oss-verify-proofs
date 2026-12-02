(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Deflate.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS GzErrorS StrError GzRunS GzRunFacts GzPathS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzDinvDef.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzWokC.

From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzBoundS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require DeflateState Api14.
Import ListNotations.
Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).

Definition gz_wokx (g : gzst) : Prop :=
  (gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg)
  /\ (forall z ds, gz_strm g = GzDef z ds -> Deflate.deflateStateCheck ds = false

                   /\ GzDinvDef.gz_dinv z ds)

  /\ GzPathS.gz_path_ok g.
Definition gz_wokw (g : gzst) : Prop := gz_wok g /\ gz_wokx g.

Definition wrel (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  gz_wokw (snd r) /\ Permutation (gz_blks (snd r)) kept /\ gz_self (snd r) = gz_self g

  /\ (gz_s32 (gz_err g) -> gz_s32 (gz_err (snd r))).

Definition gz_init_run_stmt : Prop :=
  forall g, gz_wokw g -> gz_size g = 0 ->
    GzRunS.gz_runS 7 7 ZHooksD.G0 (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g) (gz_blks g) (wrel g).

Definition gz_wokwc (g : gzst) : Prop := GzWokC.gz_wokc g /\ gz_wokx g.

Definition wrelc (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  gz_wokwc (snd r) /\ Permutation (gz_blks (snd r)) kept /\ gz_self (snd r) = gz_self g
  /\ (gz_s32 (gz_err g) -> gz_s32 (gz_err (snd r))).

Definition gz_comp_run_stmt : Prop :=
  forall g ext flush, gz_wokwc g -> 0 <= flush <= 5 ->
    (forall a, gz_next_in g = GpAt a -> 0 < gz_avail_in g -> gz_avail_in g <= zlen ext /\ byte_list ext) ->
    ((forall a, gz_next_in g <> GpAt a) \/ gz_avail_in g = 0 -> ext = []) ->
    GzRunS.gz_runS 8 8 ZHooksD.G0
      (fun hk => gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ext flush) (gz_blks g)
      (fun r kept => wrelc g (fst r) kept /\ (gz_wokw g -> wrel g (fst r) kept)
                     /\ gz_avail_in (snd (fst r)) <= gz_avail_in g
                     /\ (forall q, gz_next_in g = GpBuf q -> gz_size g <> 0 ->
                           exists q1, gz_next_in (snd (fst r)) = GpBuf q1)).

Lemma gz_wokw_wokwc : forall g, gz_wokw g -> gz_wokwc g.
Proof. intros g (W & X). exact (conj (GzWokC.gz_wok_wokc g W) X). Qed.

Definition gz_zero_run_stmt : Prop :=
  forall g, gz_wokw g -> 0 < gz_skip g ->
    GzRunS.gz_runS 8 8 ZHooksD.G0
      (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g) (wrel g).

Definition gz_write_run_stmt : Prop :=
  forall g a src len, gz_wokw g -> 0 < len < 2^31 -> len <= zlen src -> byte_list src ->
    GzRunS.gz_runS 8 8 ZHooksD.G0
      (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len) (gz_blks g)
      (fun r kept => wrel g r kept /\ 0 <= fst r <= len).

Definition gzwrite_run_stmt : Prop :=
  forall g a src len, (gz_mode g = GZ_WRITE -> gz_wokw g) -> 0 <= len < 2^32 ->
    (len < 2^31 -> len <= zlen src /\ byte_list src) ->
    GzRunS.gz_runS 8 8 ZHooksD.G0
      (fun hk => gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len) (gz_blks g)
      (fun r kept => (gz_mode g = GZ_WRITE -> wrel g r kept)
                     /\ (gz_mode g <> GZ_WRITE -> r = (0, g) /\ Permutation (gz_blks g) kept)
                     /\ 0 <= fst r <= len).

Definition gz_comp_run_L_stmt : Prop :=
  forall g flush, gz_wokw g -> 0 <= flush <= 5 ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0
      (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush) (gz_blks g) (wrel g).

Definition gz_comp_run_bufs_stmt : Prop :=
  forall g flush, gz_wokw g -> 0 <= flush <= 5 -> gz_size g <> 0 ->
    GzRunFacts.gz_runL 1 1 ZHooksD.G0
      (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush) (gz_blks g) (wrel g).

Definition gz_zero_run_fine_stmt : Prop :=
  forall g, gz_wokw g -> 0 < gz_skip g ->
    GzRunFacts.gz_runLd (fun r => if gz_size (snd r) =? 0 then 7 else 8) 8 ZHooksD.G0
      (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g) (wrel g).

Definition gz_write_lfr_stmt : Prop :=
  forall garb g flush a src len,
    GzRunFacts.gz_lfr garb (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g)
    /\ GzRunFacts.gz_lfr garb (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush)
    /\ GzRunFacts.gz_lfr garb (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g)
    /\ GzRunFacts.gz_lfr garb (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len)
    /\ GzRunFacts.gz_lfr garb (fun hk => gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len).

Definition def_end_run_stmt : Prop :=
  forall garb z ds, Deflate.deflateStateCheck ds = false ->
    GzRunFacts.gz_runL 0 0 garb (fun hk => Deflate.deflateEnd_m (ZHooksS.gh_z hk) ds (mkZCall [] 0 z))
      (gz_def_blks ds) (fun _ kept => kept = []).

Definition wtot (g : gzst) (r : Z * gzst) : Prop := gz_wokw (snd r) /\ gz_self (snd r) = gz_self g.

Definition gz_init_tot_stmt : Prop :=
  forall g, gz_wokw g -> gz_size g = 0 ->
    GzRunFacts.gz_totL ZHooksD.G0 (fun hk => gz_init_m hk (GzErrorS.gz_error_h hk) g) (wtot g).

Definition gz_comp_tot_stmt : Prop :=
  forall g flush, gz_wokw g -> 0 <= flush <= 5 ->
    GzRunFacts.gz_totL ZHooksD.G0
      (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush) (wtot g).

Definition gz_zero_tot_stmt : Prop :=
  forall g, gz_wokw g -> 0 < gz_skip g ->
    GzRunFacts.gz_totL ZHooksD.G0
      (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (wtot g).

Definition gz_write_tot_stmt : Prop :=
  forall g a src len, gz_wokw g -> 0 <= len < 2^31 -> len <= zlen src -> byte_list src ->
    GzRunFacts.gz_totL ZHooksD.G0
      (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len)
      (fun r => wtot g r /\ 0 <= fst r <= len).

Definition gzwrite_tot_stmt : Prop :=
  forall g a src len, (gz_mode g = GZ_WRITE -> gz_wokw g) -> 0 <= len < 2^32 ->
    (len < 2^31 -> len <= zlen src /\ byte_list src) ->
    GzRunFacts.gz_totL ZHooksD.G0
      (fun hk => gzwrite_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len)
      (fun r => (gz_mode g = GZ_WRITE -> wtot g r) /\ (gz_mode g <> GZ_WRITE -> r = (0, g)) /\ 0 <= fst r <= len).

Definition gz_dinv_init_stmt : Prop :=
  forall (St : Type) (hk : zhooks St) (zc : ZCall) (level strategy : Z) (s s' : St) (ds : DeflateState.deflate_state)
         (zr : ZRet),
    Api14.deflateInit2_14_m hk zc level 8 31 8 strategy s = MRet ((Some ds, zr), s') ->
    GzDinvDef.gz_dinv (zr_strm zr) ds.

Definition wrel_b (g : gzst) (r : Z * gzst) (kept : list N) : Prop :=
  wrel g r kept /\ (GzBoundS.gz_lowU g -> GzBoundS.gz_lowU (snd r)) /\ GzBoundS.gz_sum (snd r) <= GzBoundS.gz_sum g.

Definition gz_comp_run_b_stmt : Prop :=
  forall g flush, gz_wokw g -> 0 <= flush <= 5 ->
    GzRunS.gz_runS 8 8 ZHooksD.G0
      (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush) (gz_blks g) (wrel_b g).

Definition gz_comp_run_L_b_stmt : Prop :=
  forall g flush, gz_wokw g -> 0 <= flush <= 5 ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0
      (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush) (gz_blks g) (wrel_b g).

Definition gz_comp_run_bufs_b_stmt : Prop :=
  forall g flush, gz_wokw g -> 0 <= flush <= 5 -> gz_size g <> 0 ->
    GzRunFacts.gz_runL 1 1 ZHooksD.G0
      (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g flush) (gz_blks g) (wrel_b g).

Definition gz_zero_run_b_stmt : Prop :=
  forall g, gz_wokw g -> 0 < gz_skip g -> GzBoundS.gz_bndU g -> gz_u32 (gz_have g) ->
    GzRunS.gz_runS 8 8 ZHooksD.G0
      (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g) (wrel_b g).

Definition gz_zero_run_fine_b_stmt : Prop :=
  forall g, gz_wokw g -> 0 < gz_skip g -> GzBoundS.gz_bndU g -> gz_u32 (gz_have g) ->
    GzRunFacts.gz_runLd (fun r => if gz_size (snd r) =? 0 then 7 else 8) 8 ZHooksD.G0
      (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g) (wrel_b g).

Definition gz_write_run_pb_stmt : Prop :=
  forall g a src len, gz_wokw g -> 0 < len < 2^31 -> len <= zlen src -> byte_list src ->
    GzRunS.gz_runS 8 8 ZHooksD.G0
      (fun hk => gz_write_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g a src len) (gz_blks g)
      (fun r kept => wrel g r kept /\ 0 <= fst r <= len
         /\ (gz_posbound g -> gz_u32 (gz_have g) -> gz_pos g + gz_skip g + gz_have g + len <= GZ_OFF_MAX ->
               gz_posbound (snd r))
         /\ (gz_posbound g -> gz_u32 (gz_have g) -> GzBoundS.gz_sum (snd r) <= GzBoundS.gz_sum g + len)).

Definition gz_zero_run_fine_pb_stmt : Prop :=
  forall g, gz_wokw g -> 0 < gz_skip g ->
    GzRunFacts.gz_runLd (fun r => if gz_size (snd r) =? 0 then 7 else 8) 8 ZHooksD.G0
      (fun hk => gz_zero_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g) (gz_blks g)
      (fun r kept => wrel g r kept
         /\ (gz_posbound g -> gz_u32 (gz_have g) -> gz_posbound (snd r))
         /\ (gz_posbound g -> gz_u32 (gz_have g) -> GzBoundS.gz_sum (snd r) <= GzBoundS.gz_sum g)
         /\ gz_have (snd r) = gz_have g).

Definition gz_comp_nf_drain_stmt : Prop := forall g, gz_wokw g -> 8 <= gz_size g ->
  GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => gz_comp_m hk (GzErrorS.gz_error_h hk) StrError.strerror_m g ZW_NO_FLUSH) (gz_blks g)
    (fun r kept => wrel g r kept /\ (fst r = 0 -> gz_avail_in (snd r) = 0)).
