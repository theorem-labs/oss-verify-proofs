(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Mem Frame.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.FO Require Import FOCore.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF ITreeAU2 LazyCall.
Local Open Scope Z_scope.

Section Regions.
Variable segs : list Segment.

Definition agrees (area : Z -> Prop) (m m' : word -> option byte) : Prop :=
  forall a, area a ->
    m' (Mem.wa a) = m (Mem.wa a) /\
    (wview segs m (Mem.wa a) <> None -> wview segs m' (Mem.wa a) <> None).

Definition local_to {Context : Type} area (P : (word -> option byte) -> Context -> Prop) : Prop :=
  forall m m' mo, agrees area m m' -> P m mo -> P m' mo.

Lemma spatial_frame {Context : Type} area P (post : machine_state -> Prop) ms (mo : Context) :
  local_to area P -> (forall ms', post ms' -> agrees area (ms_mem ms) (ms_mem ms')) ->
  forall ms', post ms' -> P (ms_mem ms) mo -> P (ms_mem ms') mo.
Proof. intros local preserved ms' result. exact (local _ _ mo (preserved ms' result)). Qed.

Lemma munch_agrees W area m m' :
  (forall a, area a -> 0 <= a < 2^64 /\ outside W a) ->
  munch W m m' -> wmono segs m m' -> agrees area m m'.
Proof.
  intros apart unchanged writable a inside. destruct (apart a inside) as [bounded untouched].
  split; [apply unchanged; now rewrite Mem.wa_unsigned by exact bounded|apply writable].
Qed.

Lemma interval_apart W base len :
  0 <= base -> base + len <= 2^64 -> disjoint_from W base len ->
  forall a, base <= a < base + len -> 0 <= a < 2^64 /\ outside W a.
Proof.
  intros lower upper disjoint a inside. split; [lia|].
  exact (disjoint_outside W base len a disjoint inside).
Qed.



Theorem from_writes R post ms allowed bound canonical actual area P W :
  LazyCall.framed segs R post ms ->
  ITreeAU2.acct_ok bound R allowed canonical ->
  ITreeAU2.mrel allowed canonical actual -> m_halted canonical = None ->
  (forall ms', post ms' ->
    munch W (ms_mem ms) (ms_mem ms') /\ wmono segs (ms_mem ms) (ms_mem ms')) ->
  (forall a, area a -> 0 <= a < 2^64 /\ outside W a) ->
  local_to area P -> LazyCall.stable (fun s mo => P (ms_mem s) mo) ->
  P (ms_mem ms) actual ->
  LazyCall.wp segs (fun T => T)
    (fun c' => post (cfg_ms c') /\ P (ms_mem (cfg_ms c')) (cfg_model c') /\
      ITreeAU2.mrel allowed canonical (cfg_model c')) (mkCfg ms actual).
Proof.
  intros call account related running effects apart local stable entry.
  eapply (LazyCall.frame_from_account segs R post ms allowed bound canonical actual
    (fun s mo => P (ms_mem s) mo)); try eassumption.
  eapply spatial_frame; [exact local|]. intros ms' result.
  destruct (effects ms' result) as [unchanged writable].
  exact (munch_agrees W area _ _ apart unchanged writable).
Qed.
End Regions.
