(* unit-d (Part D, deflateCopy P,           ): deflateCopy on P, CLOSED: ZdCopyP.copy_ok over HookRawPProof's hooks (DP's
   malloc / free specs), as        's ZdInitClosedP wires init2 on P. Wiring only; the statement is ZdStmt2DP's
   deflateCopy_stmtP at ZdRepP.srep_def (ZdLib2DP's COPY premise, when it has one). NEW.
   zlib 1.4 (                  , the P twin of             's 1.4                    , D5         ): copy_ok's Section
   takes three more rows for the model's copy DeflPend.dcpy14 (           's                hypotheses of the walk until
   they exist;             's                DeflPend.PH s1 a named premise until s2's flip): DEQ_DC14 (the twin
   relation of the two copies), RDI_DC14 (the copy's dsk_rdi), PH_DEQ (PH of the source's model state from the twin
   relation: the flip's row). They are PREMISES of copy_closedP, after rc, in copy_ok's exact text (the three
   definitions below, U's word for word: they are image free), until their owners' lemmas land: a taker writes
   `copy_closedP rc DEQ RDI PHD`. *)
From Stdlib Require Import ZArith.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require RF_malloc_spec RF_free_spec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi Require HookRawPProof.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import DeflateState.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require DeflPend.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Zd Require ZdDeqU ZdRdiDefU.   (* image free *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Tr2.Sp Require ZdStmt2DP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdRepP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require ZdCopyP.
Local Open Scope Z_scope.

(** the three rows, named, word for word copy_ok's Section hypotheses *)
Definition DEQ_DC14_row : Prop :=
  forall s1 s2 b0 bw bp bh bb gw gp gb gw' gp' gb', ZdDeqU.DEQs s1 s2 -> DeflPend.PH s1 ->
    0 < ds_w_size s1 -> 0 <= ds_strstart s1 - ds_insert s1 < 2 ^ 32 -> 0 <= ds_high_water s1 <= 2 * ds_w_size s1 ->
    0 <= ds_pending_out s1 -> ds_pending_out s1 + ds_pending s1 <= 4 * ds_lit_bufsize s1 ->
    0 <= ds_lit_bufsize s1 -> ds_lit_bufsize s1 + ds_sym_next s1 <= 4 * ds_lit_bufsize s1 ->
    ZdDeqU.DEQs (DeflPend.dcpy14 s1 b0 bw bp bh bb gw gp gb) (DeflPend.dcpy14 s2 b0 bw bp bh bb gw' gp' gb').
Definition RDI_DC14_row : Prop :=
  forall ds z b0 bw bp bh bb gw gp gb, ZdRdiDefU.dsk_rdi ds z -> DeflPend.PH ds ->
    0 < ds_w_size ds -> 0 <= ds_strstart ds - ds_insert ds < 2 ^ 32 -> 0 <= ds_high_water ds <= 2 * ds_w_size ds ->
    0 <= ds_pending_out ds -> ds_pending_out ds + ds_pending ds <= 4 * ds_lit_bufsize ds ->
    0 <= ds_lit_bufsize ds -> ds_lit_bufsize ds + ds_sym_next ds <= 4 * ds_lit_bufsize ds ->
    ZdRdiDefU.dsk_rdi (DeflPend.dcpy14 ds b0 bw bp bh bb gw gp gb) z.
Definition PH_DEQ_row : Prop := forall s1 s2, ZdDeqU.DEQs s1 s2 -> DeflPend.PH s1.

Theorem copy_closedP : forall rc : runConstT, DEQ_DC14_row -> RDI_DC14_row -> PH_DEQ_row ->
  @ZdStmt2DP.deflateCopy_stmtP rc ZdRepP.srep_def.
Proof.
  intros rc DEQ RDI PHD.
  eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd.ZdCopyP.copy_ok; [| | | exact DEQ| exact RDI| exact PHD].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.HookRawPProof.zalloc_hook_denied_ok;
      first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof ].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.HookRawPProof.zalloc_hook_granted_ok;
      first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof ].
  - eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zi.HookRawPProof.zfree_hook_raw_ok;
      first [ exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_malloc_spec.rmalloc_spec
            | exact OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.RF_free_spec.rfree_spec_proof ].
Qed.
