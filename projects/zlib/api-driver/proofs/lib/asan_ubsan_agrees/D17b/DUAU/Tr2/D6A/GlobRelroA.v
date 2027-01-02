(*                      (           ,                       ; api r2         , ASAN+UBSAN pin                     , lps         ):
                                 ,                 11-15 ASan+UBSan text                            (            unreplayed edition, md5                                 ) by
                       module paths only (           's              rules, kits keeping their sub-folder: Both/D6A/X ->
   DUAU/Tr2/D6A/X; AddrA -> AddrAU, DAImg -> DAUImg), 11-15 addresses in comments shown as [a1115].
   RETARGET r1 (                                          ; the indices below are the 11-15 comments' "shadow bytes ..."):
   - the RELRO page's 1024 shadow bytes are at (addr! (AsanEmbed.ASHOFF + AddrAU.seg2_lo / 8)), word for word the address of
     AU ABase.artcells' last conjunct (           's RETARGET r1 of ABase: GNU_RELRO = segment 2), so relro_sh_cellsA's
     `exact AC` stands; Lib.AddrEval is imported for addr!;
   - the RELRO globals by name: z_errmsg -> AddrAU.d_z_errmsg, static_l_desc / static_d_desc / static_bl_desc ->
     AddrAU.d_static_l_desc / d_static_d_desc / d_static_bl_desc (configuration_table was already DeflPremA.CFG_TBL_A,
     stdout AddrAU.d_stdout);
   - the windows into ARELRO_SH_BYTES, (object - seg2_lo) / 8 on the AU layout (AU ABase l.116-129, from the AU
     asan_globals table): configuration_table 92 -> 432 (20 bytes), static_l_desc 116 -> 456, static_d_desc 124 -> 464,
     static_bl_desc 132 -> 472 (4 each), z_errmsg 140 -> 480 (10), stdout's shadow byte 174 -> 514; each window is re-checked
     by the proofs' own vm_compute against the address and against ARELRO_SH_BYTES's zeros.
   Statement shapes unchanged; only image values moved. *)
(* reloc17b c795c441c94ce50ed6e26b086b6c8215 *)
(* reloc14 1cbb204bbbff13765ea5474f526acb1a *)
(* S17 (         ,           , the D2 rebase): every image constant in this file is set 17's, moved from set 16 by
                     over the measured s16 -> s17 bands (.rodata +0, code +0x30 / +0x44 / +0x1d4 around dsl_step's
   D2 change and dslp_params_d2, .init/.fini_array +0x1d0, the rest of RELRO and all data +0x1c0, shadows with them;
   checked: ASAN_GLOBALS_A and UDESCS_A equal the s17 ELF's tables, artcells' static cells the s17 ELF's .data).
   'set-16' / 's16' in the comments below name the build they were first written for. *)
(*           (ASan layer, r0           , fix3 of note defect1220,           YES): the shadow of the RELRO page
   [[a1115], [a1115]) from ABase.artcells, which fix3 extends by that shadow's 1024 bytes as start-up left them
   (ARELRO_SH_BYTES at [a1115]: zeros but the redzones of the five RELRO globals configuration_table, static_l_desc,
   static_d_desc, static_bl_desc and z_errmsg). They are no client address, so the heap interface keeps them only
   through AHEAP (AI_rtcells), not through glob_shzA's GS_ACI.
     [cfg_shz_artA]: configuration_table's 160 bytes, shz0 (DeflPremA.dcfg_okA's second half; the GS_CFG law);
     [zerrmsg_shz_artA]: z_errmsg's 10 slots, shz0 (       's GS_ZTAB,        's DFPRE);
     [relro_desc_shz_artA]: the three static tree descriptors, shz0 (part of TreesApiF6a.trees_tab_shz);
     [stdout_sho_artA]: the shadow byte of musl's `stdout` pointer ([a1115]), 0 (      's GS_SHO);
     [relro_sh_wrA]: the page's shadow writable (what __asan_unregister_globals' memsets need at exit).
   A law in the AHEAP form, `forall L RNG st LB m, AHEAPa L RNG st LB m -> shz0 ..`, is
   [fun L RNG st LB m H => cfg_shz_artA m (AMalloc_iface.AI_rtcells AI L RNG st LB m H)]. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec Mem Cells Step Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
Import ListNotations.
Local Open Scope Z_scope.

(** a window of known bytes *)
Lemma bytes_at_windowA : forall segs m a bs k n, bytes_at segs m a bs -> (k + n <= length bs)%nat ->
  bytes_at segs m (a + Z.of_nat k) (firstn n (skipn k bs)).
Proof.
  intros segs m a bs k n B H.
  rewrite <- (firstn_skipn k bs) in B. apply bytes_at_app in B as [_ B].
  rewrite length_firstn, Nat.min_l in B by lia.
  rewrite <- (firstn_skipn n (skipn k bs)) in B. apply bytes_at_app in B as [B _]. exact B.
Qed.

(** the 1024 bytes, as artcells holds them *)
Lemma relro_sh_cellsA : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  rw_cells s6a_segs m (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF + AddrAU.seg2_lo / 8)) [CB 1024 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_SH_BYTES].
Proof.
  intros m AC. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells in AC.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with s6a_segs in AC.
  repeat match type of AC with _ /\ _ => let H := fresh "C" in destruct AC as [H AC] end.
  exact AC.
Qed.

Lemma relro_sh_wrA : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  wr_at s6a_segs m (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF + AddrAU.seg2_lo / 8)) 1024.
Proof. intros m AC. exact (proj2 (relro_sh_cellsA m AC)). Qed.

Lemma relro_sh_bytesA : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  bytes_at s6a_segs m (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF + AddrAU.seg2_lo / 8)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.ARELRO_SH_BYTES.
Proof.
  intros m AC. destruct (relro_sh_cellsA m AC) as [[_ BA] _]. cbn [cells_bytes cbytes] in BA.
  rewrite app_nil_r in BA. exact BA.
Qed.

(** n zero shadow bytes at [a1115] + k (k, n read off ARELRO_SH_BYTES) *)
Ltac sh_window AC k n :=
  let BA := fresh "BA" in
  pose proof (bytes_at_windowA s6a_segs _ _ _ k n (relro_sh_bytesA _ AC) ltac:(vm_compute; lia)) as BA;
  unfold shz0, u8ro;
  lazymatch goal with |- bytes_at _ _ ?s (repeat _ ?c) =>
    replace s with ((addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF + AddrAU.seg2_lo / 8)) + Z.of_nat k) by (vm_compute; reflexivity);
    replace c with n by (vm_compute; reflexivity)
  end;
  exact BA.

(** configuration_table (DeflPremA.CFG_TBL_A = [a1115], 160 bytes): shadow bytes 380 .. 399 (S18: +44; S17: +56, the globals
    moved 0x1c0) *)
Lemma cfg_shz_artA : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  shz0 s6a_segs m DeflPremA.CFG_TBL_A 160.
Proof. intros m AC. sh_window AC 432%nat 20%nat. Qed.
(* zlib 1.4 (                 ; TEAM-BOARD       ): the five RELRO globals sit 0x900 lower, so every shadow index below
   is the 1.3.1 one - 288 (92, 140, 116 / 124 / 132, 174); each is re-checked by vm_compute against the address *)

(** z_errmsg ([a1115], 80 bytes): shadow bytes 428 .. 437 (S18: +44) *)
Lemma zerrmsg_shz_artA : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  shz0 s6a_segs m AddrAU.d_z_errmsg 80.
Proof. intros m AC. sh_window AC 480%nat 10%nat. Qed.

(** static_l_desc / static_d_desc / static_bl_desc (32 bytes each): shadow bytes 404 .., 412 .., 420 .. (S18: +44) *)
Lemma relro_desc_shz_artA : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  shz0 s6a_segs m AddrAU.d_static_l_desc 32 /\ shz0 s6a_segs m AddrAU.d_static_d_desc 32 /\ shz0 s6a_segs m AddrAU.d_static_bl_desc 32.
Proof.
  intros m AC. split; [| split].
  - sh_window AC 456%nat 4%nat.
  - sh_window AC 464%nat 4%nat.
  - sh_window AC 472%nat 4%nat.
Qed.

(** musl's `stdout` (AddrAU.d_stdout = [a1115], FILE *const in RELRO): its shadow byte (byte 462; S18: was 418; S17: was 362) is 0 *)
Lemma stdout_sho_artA : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m ->
  u8ro s6a_segs m (shadow_of AddrAU.d_stdout) [Z_to_bv 8 0].
Proof.
  intros m AC. unfold u8ro.
  pose proof (bytes_at_windowA s6a_segs _ _ _ 514 1 (relro_sh_bytesA _ AC) ltac:(vm_compute; lia)) as BA.
  replace (shadow_of AddrAU.d_stdout) with ((addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanEmbed.ASHOFF + AddrAU.seg2_lo / 8)) + Z.of_nat 514) by (vm_compute; reflexivity).
  exact BA.
Qed.
