(** * MgU.GzInst.GzOblMgEUI — the five MU callee premises of the write instance, discharged (       , TL 06:37Z item 3,
      2026-11-04)

                  's MgU/GzInst/GzOblMgEU took five callee contracts at minigzip's UBSan image MU as named premises
    (WRITE, MEMSET, MEMCPY, STRLEN, SNPRINTF).  Each is proved here at [gr_csMgU], [gaddr],        's MU W env
    ([genvW] / [gframeW]), from its plain bridge relocated to MU by
    - write(2): MgU/GzInst/GzBridgesWEU's [br_write_eW] (plain GzInst/GzBridgesWE; machine side        's
      MgU/GzH/MuslSys [write_spec] at 0x2e55c);
    - memset / memcpy: MgU/GzInst/GzBridgesMemU then GzBridgesTWU (plain GzBridgesMem / GzBridgesTW; MgU/P's F_memset
      0x2dddc / F_memcpy 0x2d9d8);
    - strlen: MgU/GzInst/GzBridgesStrU then GzBridgesTWU (plain GzBridgesStr; MgU/GzH/MuslStr 0x2e028);
    - snprintf "%s%s%s" (gz_error's): MgU/GzC3/BrSnprintfU then GzBridgesTWU (plain GzC3/BrSnprintf; MgU/P's
      F_snprintf_sn chain at 0x28cb4; rodata below MU's 0x2f000).
    The stack rows are by computation: write's 16 <= gr_csMgU CWrite = 16, snprintf's SNP_DEPTH 5936 <= 8192.
    Tops: [gu_gz_write_mu_i] / [gu_gzclose_wr_mu_i] are GzOblMgEUT's [gu_gz_write_mu] / [gu_gzclose_wr_mu] (U6's
    up_gz_write / up_gzclose_wr at the MU table) with no premise left.  No Axiom, no Admitted.  NEW. *)

From Stdlib Require Import ZArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Lib Require Import Ceiling.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.P Require Import Rnd.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.Gz Require Import GzDefs GzOps GzContracts GzCalleesE.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require Import GzSt GzModelsRS GzOblMg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzInst Require GzOblMgE GzStrerrorW.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.GzU Require UCallees UGzLibP.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Lib Require Import ImageU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.Gz Require Import GzPcU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require Import GzEnvW GzOblMgEU GzOblMgEUT.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.GzInst Require GzBridgesRW GzBridgesWEU GzBridgesTWU.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.MgU.P Require F_snprintf_sn.
Open Scope Z_scope.

Section EUI.
Context {CE__ : Ceiling} {RN__ : RunRnd}.

(** WRITE *)
Lemma gu_write_mu : forall vs, write_spec_e usegs (gr_opsMg vs) gzio_callee_pc_u gr_csMgU gaddr genvW gframeW
  GzOblMgE.wr_okE MgU.GzInst.GzBridgesWEU.wr_refusedW MgU.GzInst.GzBridgesRW.errno_atW.
Proof.
  intros vs. unfold write_spec_e.
  exact (MgU.GzInst.GzBridgesWEU.br_write_eW GzStrerrorW.gm_strerrorW vs gr_d_init2 gr_d_deflate gr_d_reset
           gr_d_params gr_d_end gr_i_init2 gr_i_inflate gr_i_reset gr_i_end gr_csMgU ltac:(vm_compute; discriminate)).
Qed.

(** MEMSET / MEMCPY *)
Lemma gu_memset_mu : UCallees.memset_cspec gr_csMgU gaddr genvW gframeW.
Proof. exact (MgU.GzInst.GzBridgesTWU.br_memsetW gr_csMgU). Qed.

Lemma gu_memcpy_mu : UCallees.memcpy_cspec gr_csMgU gaddr genvW gframeW.
Proof. exact (MgU.GzInst.GzBridgesTWU.br_memcpyW gr_csMgU). Qed.

(** STRLEN / SNPRINTF (gz_error's) *)
Lemma gu_strlen_mu : UGzLibP.strlen_cspec gr_csMgU gaddr genvW gframeW.
Proof. exact (MgU.GzInst.GzBridgesTWU.br_strlenW gr_csMgU). Qed.

Lemma gu_snprintf3_mu : UGzLibP.snprintf3_cspec gr_csMgU gaddr genvW gframeW.
Proof. exact (MgU.GzInst.GzBridgesTWU.br_snprintf3W gr_csMgU ltac:(vm_compute; discriminate)). Qed.

(** U6's up_gz_write / up_gzclose_wr at the MU table, with no premise left. *)
Definition gu_gz_write_mu_i vs gf :=
  @gu_gz_write_mu CE__ RN__ vs gf (gu_write_mu vs) gu_memset_mu gu_memcpy_mu gu_strlen_mu gu_snprintf3_mu.
Definition gu_gzclose_wr_mu_i vs gf :=
  @gu_gzclose_wr_mu CE__ RN__ vs gf (gu_write_mu vs) gu_memset_mu gu_strlen_mu gu_snprintf3_mu.
End EUI.
