(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image Walk ITree Exec.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Malloc Require Import MallocBlocks Malloc_iface ProgDeps.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Specification Require Import PState Monad.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Prog ZIface.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require Import DState.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.DslSpec Require ZHooksD.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzStateS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require SysState DslZlibS ZHooksS GzErrorS StrError GzRunFacts.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec Require Import GzWrite_m.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require ZliftSKitP.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U Require GzCallConcU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.U.Zr Require GzZrC4cU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzZrC4.
Import ListNotations.
Open Scope Z_scope.
#[local] Abbreviation DS := (DState.dstate bptr DslZlibS.zt DslZlibS.zobj).
#[local] Abbreviation GH := (ZHooksS.gzhooks ZHooksS.zgS).

Definition zcont (f : nat) (g : gzst) (rg : Z * gzst) (hk : GH) : ZIface.SM ZHooksS.zgS (Z * gzst) :=
  let n := if gz_skip g <? gz_size g then gz_skip g else gz_size g in
  let '(r, g2) := rg in
  let k := n - gz_avail_in g2 in
  let g3 := gz_set_skip (gz_skip g2 - k) (gz_set_pos (SysState.s64 (gz_pos g2 + k)) g2) in
  if r =? -1 then ZIface.sret (-1, gz_set_next_in (GpBuf 0) (gz_set_avail_in 0 g3))
  else if gz_skip g3 =? 0 then ZIface.sret (0, g3)
  else zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m f false g3.

Lemma pass_run_eq : forall (hk : GH) f first g gh x gh1,
  gz_comp_x hk (GzErrorS.gz_error_h hk) StrError.strerror_m (GzZrC4cU.zpass_in first g) [] ZW_NO_FLUSH gh
    = Prog.MRet (x, gh1) ->
  zero_loop hk (GzErrorS.gz_error_h hk) StrError.strerror_m (S f) first g gh
  = (let '(r, g2, _) := x in zcont f g (r, g2) hk) gh1.
Proof.
  intros hk f first g gh x gh1 E.
  cbn [zero_loop]. cbv zeta. unfold gz_comp_m, ZIface.sbind.
  change (gz_set_next_in (GpBuf 0) (gz_set_avail_in (if gz_skip g <? gz_size g then gz_skip g else gz_size g)
            (if first then gz_set_in (buf_set (gz_in g) (splice (buf_bytes (gz_in g)) 0
               (repeat 0 (Z.to_nat (if gz_skip g <? gz_size g then gz_skip g else gz_size g))))) g else g)))
    with (GzZrC4cU.zpass_in first g).
  rewrite E. cbn [Prog.mbind fst snd]. destruct x as [[r g2] e]. unfold ZIface.sret. cbn [Prog.mbind fst snd].
  reflexivity.
Qed.

Lemma zliftS_run_eq : forall {A} (m m' : GH -> ZIface.SM ZHooksS.zgS A) (d : DS) st
    (Q : A * DS -> PState -> machine_state -> Prop) ms,
  m (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) = m' (ZHooksS.hooksS ZHooksD.G0) (ZHooksS.gs0 d) ->
  implM GzCallConcU.gzc_psegsU (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m' d) st Q ms ->
  implM GzCallConcU.gzc_psegsU (ZHooksS.zliftS raw_malloc raw_free ZHooksD.G0 m d) st Q ms.
Proof.
  intros A m m' d st Q ms E H.
  rewrite (ZliftSKitP.zliftS_gs0 raw_malloc raw_free A ZHooksD.G0 m d).
  rewrite (ZliftSKitP.zliftS_gs0 raw_malloc raw_free A ZHooksD.G0 m' d) in H.
  rewrite E. exact H.
Qed.

Lemma zcont_lfr : forall garb f g rg, GzRunFacts.gz_lfr garb (fun hk => zcont f g rg hk).
Proof.
  intros garb f g [r g2]. unfold zcont. cbv beta iota zeta.
  destruct (r =? -1); [apply GzRunFacts.gz_lfr_ret|].
  destruct (_ =? 0); [apply GzRunFacts.gz_lfr_ret| apply GzZrC4.zero_loop_lfr].
Qed.
