(*            (shared C5               , rules                ):                              ,                 11-15 text                           (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (            ,                , retarget_r5 REVIEW decided against the AU vocabulary): REAL(strlen)'s slot is
   AddrAU.d__ZN14__interception11real_strlenE and the intercept flag's word (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE
   + 0xf8)), as AU CalleeI6a.rt_real_slots reads them (the flag = byte 3: common_flags_dont_use + 251) and AU ABase.artcells holds
   them. Every 11-15 value in code and comments is replaced by these names. *)
(* reloc14 5ef7096122e5e87ca7ee5a7436d1000a *)
(*           (ASan layer, r0           ,                RTSL): the three cells the strlen interceptor reads
   (CalleeI6a.rt_real_slots: REAL(strlen), the intercept flag, asan_inited) from ABase.artcells, which fix2 extends by
   REAL(strlen)'s slot (AddrAU.d__ZN14__interception11real_strlenE = AddrAU.f_strlen). The intercept flag is byte 3 of
   artcells' word at common_flags_dont_use + 0xf8 (common flags + 248), asan_inited is artcells' own cell. So a Section hypothesis
   `forall L RNG st LB m, AHEAPa L RNG st LB m -> rt_real_slots m` is
   [fun L RNG st LB m H => rt_real_slotsA m (AMalloc_iface.AI_rtcells AI L RNG st LB m H)]. *)
From Stdlib Require Import ZArith NArith List Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.   (* addr!, for the flag word's name (RETARGET) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import PropExec Mem Step.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Cells.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW Require AImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeI6a.
Import ListNotations.
Local Open Scope Z_scope.

Lemma rt_real_slotsA : forall m, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells m -> CalleeI6a.rt_real_slots m.
Proof.
  intros m AC. unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.ABase.artcells in AC.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.AsanW.AImg.asegs with s6a_segs in AC.
  repeat match type of AC with _ /\ _ => let H := fresh "C" in destruct AC as [H AC] end.
  unfold CalleeI6a.rt_real_slots. split; [| split].
  - (* REAL(strlen): artcells' cell at AddrAU.d__ZN14__interception11real_strlenE *)
    unfold cell. change (zw AddrAU.d__ZN14__interception11real_strlenE) with (wa (AddrAU.d__ZN14__interception11real_strlenE + Z.of_nat 0)). rewrite <- ov_rdn.
    lazymatch goal with H : rw_cells _ _ AddrAU.d__ZN14__interception11real_strlenE _ |- _ =>
      rewrite (rw_cells_readn s6a_segs m AddrAU.d__ZN14__interception11real_strlenE _ 0 _ 8 H eq_refl eq_refl) end.
    cbn [Cells.cbytes].
    f_equal; try (apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity).
  - (* the intercept flag: byte 3 of the word at common_flags_dont_use + 0xf8 *)
    let fa := eval vm_compute in (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8) in
    lazymatch goal with H : rw_cells _ _ fa _ |- _ => destruct H as [[_ BA] _] end.
    cbn [Cells.cells_bytes Cells.cbytes] in BA. rewrite app_nil_r in BA.
    unfold cell.
    lazymatch goal with |- PropExec.rdn _ _ ?a _ = _ => replace a with (wa ((addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8)) + Z.of_nat 3)) by reflexivity end.
    (* MemRel.cell reads with the top-level PropExec.rdn, Lib.Mem with Lib.PropExec's: meet at ov_read_bytes *)
    rewrite <- ov_rdn.
    rewrite (bytes_at_ov_read s6a_segs m (addr! (AddrAU.d__ZN11__sanitizer21common_flags_dont_useE + 0xf8)) _ 3 1 BA ltac:(rewrite length_le8; lia)).
    f_equal; try (apply STower.bytes_eq_of_unsigned'; vm_compute; reflexivity).
  - (* asan_inited *)
    assumption.
Qed.
