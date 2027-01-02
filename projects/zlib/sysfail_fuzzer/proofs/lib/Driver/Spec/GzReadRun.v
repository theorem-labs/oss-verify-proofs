(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia Sorting.Permutation.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require ZHooksS StrError GzErrorS GzReadM GzReadFuel GzRunFacts.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation strerr := StrError.strerror_m.
#[local] Abbreviation gzerr := (@GzErrorS.gz_error_h).



Definition gz_msgok (g : gzst) : Prop := gz_err g = Z_MEM_ERROR -> gz_msg g = GzNoMsg.
Definition gz_rhinvE (g : gzst) : Prop := GzReadM.gz_rhinv g /\ gz_msgok g.
Definition gz_rinvE (g : gzst) : Prop := GzReadM.gz_rinv g /\ gz_msgok g.

 
Definition rrelI {A : Type} (I : gzst -> Prop) (g : gzst) (r : A * gzst) (kept : list N) : Prop :=
  I (snd r) /\ Permutation (gz_blks (snd r)) kept /\ gz_self (snd r) = gz_self g.
Definition rrel {A : Type} (g : gzst) (r : A * gzst) (kept : list N) : Prop := rrelI gz_rhinvE g r kept.



Definition rrelB {A : Type} (g : gzst) (r : A * gzst) (kept : list N) : Prop :=
  Permutation (gz_blks (snd r)) kept /\ gz_self (snd r) = gz_self g /\ gz_msgok (snd r).

 

 
Definition gz_avail_run_stmt : Prop :=
  forall g, gz_rhinvE g -> 0 < gz_size g ->
    GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) (gz_blks g) (rrel g).

 
Definition gz_look_run_stmt : Prop :=
  forall g, gz_rinvE g ->
    GzRunFacts.gz_runL 4 4 ZHooksD.G0 (fun hk => GzReadFuel.rd_look strerr hk g) (gz_blks g) (rrel g).

 
Definition gz_decomp_out_run_stmt : Prop :=
  forall g f, gz_rinvE g -> gz_how g = GZIP ->
    GzRunFacts.gz_runL 2 2 ZHooksD.G0 (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g)) (gz_blks g) (rrel g).

 
Definition gz_decomp_user_run_stmt : Prop :=
  forall g f n, 0 < n -> gz_rinvE g -> gz_how g = GZIP ->
    GzRunFacts.gz_runL 2 2 ZHooksD.G0 (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n) (gz_blks g)
      (rrelI (fun g' => gz_rhinvE (gz_set_have 0 g')) g).

 
Definition gz_fetch_run_stmt : Prop :=
  forall g f, gz_rinvE g ->
    GzRunFacts.gz_runL 5 5 ZHooksD.G0 (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g) (gz_blks g) (rrel g).

 
Definition gz_skip_run_stmt : Prop :=
  forall g f, gz_rhinvE g ->
    GzRunFacts.gz_runL 6 6 ZHooksD.G0 (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f g) (gz_blks g)
      (rrel g).

 
Definition gz_read_run_stmt : Prop :=
  forall g f len, gz_rhinvE g ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f len g)
      (gz_blks g) (rrel g).

 
Definition gzread_run_stmt : Prop :=
  forall g f len, gz_rhinvE g ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0 (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f len g)
      (gz_blks g) (rrel g).

 

Definition gz_avail_runB_stmt : Prop :=
  forall g, gz_rhinvE g -> 0 < gz_size g ->
    GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) (gz_blks g) (rrelB g).

Definition gz_look_runB_stmt : Prop :=
  forall g, gz_rinvE g ->
    GzRunFacts.gz_runL 4 4 ZHooksD.G0 (fun hk => GzReadFuel.rd_look strerr hk g) (gz_blks g) (rrelB g).

Definition gz_decomp_out_runB_stmt : Prop :=
  forall g f, gz_rinvE g -> gz_how g = GZIP ->
    GzRunFacts.gz_runL 2 2 ZHooksD.G0 (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g)) (gz_blks g)
      (rrelB g).

Definition gz_decomp_user_runB_stmt : Prop :=
  forall g f n, 0 < n -> gz_rinvE g -> gz_how g = GZIP ->
    GzRunFacts.gz_runL 2 2 ZHooksD.G0 (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n) (gz_blks g)
      (rrelB g).

Definition gz_fetch_runB_stmt : Prop :=
  forall g f, gz_rinvE g ->
    GzRunFacts.gz_runL 5 5 ZHooksD.G0 (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
      (gz_blks g) (rrelB g).

Definition gz_skip_runB_stmt : Prop :=
  forall g f, gz_rhinvE g ->
    GzRunFacts.gz_runL 6 6 ZHooksD.G0 (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f g)
      (gz_blks g) (rrelB g).

Definition gz_read_runB_stmt : Prop :=
  forall g f len, gz_rhinvE g ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f len g)
      (gz_blks g) (rrelB g).

Definition gzread_runB_stmt : Prop :=
  forall g f len, gz_rhinvE g ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0 (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f len g)
      (gz_blks g) (rrelB g).



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require GzReadCarS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateState Inflate.

Definition gz_wq (g : gzst) : Prop := forall z st, gz_strm g = GzInf z st -> GzReadCarS.wq st.
Definition gz_rdWB (g : gzst) : Prop :=
  (forall z st, gz_strm g = GzInf z st -> GzReadCarS.wb st /\ GzReadCarS.zrng z)
  /\ match gz_in g with Some (_, ii) => Forall (fun b => 0 <= b < 256) ii | None => True end.


From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require InflateInvCall.
Definition gz_ui (g : gzst) : Prop :=
  forall z st, gz_strm g = GzInf z st -> OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel.InflateInvCall.UI st.
Definition gz_rdW (g : gzst) : Prop := gz_rdWB g /\ gz_wq g /\ gz_ui g.
Definition rrelW {A : Type} (g : gzst) (r : A * gzst) (kept : list N) : Prop := rrel g r kept /\ gz_rdW (snd r).
 
Definition rrelUW {A : Type} (g : gzst) (r : A * gzst) (kept : list N) : Prop :=
  rrelI (fun g' => gz_rhinvE (gz_set_have 0 g')) g r kept /\ gz_rdW (snd r).

Definition gz_avail_runW_stmt : Prop :=
  forall g, gz_rhinvE g -> gz_rdW g -> 0 < gz_size g ->
    GzRunFacts.gz_runL 1 1 ZHooksD.G0 (fun hk => GzReadM.gz_avail_m strerr gzerr hk g) (gz_blks g) (rrelW g).
Definition gz_look_runW_stmt : Prop :=
  forall g, gz_rinvE g -> gz_rdW g ->
    GzRunFacts.gz_runL 4 4 ZHooksD.G0 (fun hk => GzReadFuel.rd_look strerr hk g) (gz_blks g) (rrelW g).
Definition gz_decomp_out_runW_stmt : Prop :=
  forall g f, gz_rinvE g -> gz_rdW g -> gz_how g = GZIP ->
    GzRunFacts.gz_runL 2 2 ZHooksD.G0 (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToOut (2 * gz_size g)) (gz_blks g)
      (rrelW g).
Definition gz_decomp_user_runW_stmt : Prop :=
  forall g f n, 0 < n -> n < 2 ^ 32 -> gz_rinvE g -> gz_rdW g -> gz_how g = GZIP ->
    GzRunFacts.gz_runL 2 2 ZHooksD.G0 (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n) (gz_blks g)
      (rrelUW g).
Definition gz_fetch_runW_stmt : Prop :=
  forall g f, gz_rinvE g -> gz_rdW g ->
    GzRunFacts.gz_runL 5 5 ZHooksD.G0 (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
      (gz_blks g) (rrelW g).
Definition gz_skip_runW_stmt : Prop :=
  forall g f, gz_rhinvE g -> gz_rdW g ->
    GzRunFacts.gz_runL 6 6 ZHooksD.G0 (fun hk => GzReadM.gz_skip_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f g)
      (gz_blks g) (rrelW g).
Definition gz_read_runW_stmt : Prop :=
  forall g f len, 0 <= len < 2 ^ 64 -> gz_rhinvE g -> gz_rdW g ->
    GzRunFacts.gz_runL 8 8 ZHooksD.G0 (fun hk => GzReadM.gz_read_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f len g)
      (gz_blks g) (rrelW g).
Definition gzread_runW_stmt : Prop :=
  forall g f len, 0 <= len < 2 ^ 32 -> gz_rhinvE g -> gz_rdW g ->
    GzRunFacts.gz_runL 9 9 ZHooksD.G0 (fun hk => GzReadM.gzread_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f f f len g)
      (gz_blks g) (rrelW g).



Definition gz_nowin (g : gzst) : Z :=
  match gz_strm g with
  | GzInf _ st => match InflateState.is_window_blk st with Some _ => 0 | None => 1 end
  | _ => 1
  end.
Definition gz_phi (g : gzst) : Z := 3 * (if gz_size g =? 0 then 1 else 0) + gz_nowin g.
Definition gz_atE (g : gzst) : bool := negb (gz_eof g =? 0) && (gz_avail_in g =? 0).


Definition gz_dead (g : gzst) : bool :=
  match gz_strm g with
  | GzInf _ st => GzReadCarS.deadst st
  | _ => true
  end.
Definition gz_mp (g : gzst) : Z :=
  if GzReadM.gz_serious g then
    (if gz_again g =? 0 then 0 else if gz_dead g || (gz_avail_in g =? 0) then 1 else 2)
  else (if gz_atE g then 1 else 2).
Definition gz_psi (g : gzst) : Z := gz_phi g + gz_mp g.
 
Definition gz_exitR (r : Z * gzst) : bool := (fst r =? -1) && (gz_have (snd r) =? 0).
 
Definition gz_chg (g : gzst) : Z := if negb (GzReadM.gz_serious g) && gz_atE g && (gz_how g =? GZIP) then 1 else 0.
Definition gz_fetch_n (g : gzst) (r : Z * gzst) : Z :=
  if gz_exitR r then gz_psi g else gz_psi g - gz_psi (snd r) + gz_chg g.

Definition gz_fetch_runPd_stmt : Prop :=
  forall g f, gz_rinvE g -> gz_rdW g ->
    GzRunFacts.gz_runLd (gz_fetch_n g) 5 ZHooksD.G0
      (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
      (gz_blks g)
      (fun r kept => rrelW g r kept
         /\ (gz_exitR r = false -> gz_psi (snd r) <= gz_psi g)
         /\ (gz_atE g = true -> gz_how g <> COPY -> gz_have (snd r) = 0)
         

         /\ (fst r = 0 -> GzReadM.gz_serious (snd r) = true ->
               GzReadM.gz_serious g = true \/ (gz_err (snd r) = Z_MEM_ERROR /\ gz_atE (snd r) = true))).



Definition gz_fetch_nS (g : gzst) (r : Z * gzst) : Z :=
  if fst r =? -1 then gz_phi g + 1 else gz_phi g - gz_phi (snd r).
Definition gz_fetch_runPdS_stmt : Prop :=
  forall g f, gz_rinvE g -> gz_rdW g -> GzReadM.gz_serious g = true ->
    GzRunFacts.gz_runLd (gz_fetch_nS g) 5 ZHooksD.G0
      (fun hk => GzReadM.gz_fetch_m strerr gzerr (@GzReadFuel.rd_look strerr) (@GzReadFuel.rd_decomp strerr f) hk f g)
      (gz_blks g)
      (fun r kept => rrelW g r kept /\ ((fst r =? -1) = false -> gz_phi (snd r) <= gz_phi g)
         /\ GzReadM.gz_serious (snd r) = true).



Definition gz_decomp_user_n (g : gzst) (r : Z * list Z * gzst) : Z :=
  if fst (fst r) =? -1 then gz_psi g + 1 else gz_psi g - gz_psi (snd r).
Definition gz_decomp_user_runPd_stmt : Prop :=
  forall g f n, 0 < n -> n < 2 ^ 32 -> gz_rinvE g -> gz_rdW g -> gz_how g = GZIP -> gz_atE g = false ->
    GzRunFacts.gz_runLd (gz_decomp_user_n g) 2 ZHooksD.G0
      (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n) (gz_blks g)
      (fun r kept => rrelUW g r kept /\ ((fst (fst r) =? -1) = false -> gz_psi (snd r) <= gz_psi g)).



Definition gz_decomp_user_nS (g : gzst) (r : Z * list Z * gzst) : Z :=
  if fst (fst r) =? -1 then gz_phi g + 1 else gz_phi g - gz_phi (snd r).
Definition gz_decomp_user_runPdS_stmt : Prop :=
  forall g f n, 0 < n -> n < 2 ^ 32 -> gz_rinvE g -> gz_rdW g -> gz_how g = GZIP -> GzReadM.gz_serious g = true ->
    GzRunFacts.gz_runLd (gz_decomp_user_nS g) 2 ZHooksD.G0
      (fun hk => GzReadFuel.rd_decomp strerr f hk g GzReadM.GzToUser n) (gz_blks g)
      (fun r kept => rrelUW g r kept /\ ((fst (fst r) =? -1) = false -> gz_phi (snd r) <= gz_phi g)
         /\ GzReadM.gz_serious (snd r) = true).
