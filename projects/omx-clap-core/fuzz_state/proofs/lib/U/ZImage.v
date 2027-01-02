(* Machine-generated data computed from the task's compiled program image (decoder-built tables and encoded data blocks); may contain fragments of third-party object code - see NOTICE. No Anthropic licence header applies to this file. *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Rares Buhai, 2026-10: written for zlib/checksum_fuzzer on the frame of the cgif proof's library; 18 of its 48 lines of code, among them its imports, match lines of proofs/cgif/cgif_rgb_fuzzer/lib/YH05.v up to addresses and numbers, and the rest is new. *)
(* Modified by Theorem Labs, 2026-11: ported to LPS 727298f3 (the revision's launch (CONFIG_RSEQ-sized auxv, execfn, group id, launch premises); the input-owned, top-anchored launch stack); with libreac/fuzz_boxreg's repair of its copy of this file (its proofs/lib/U/ZImage.v); launch_auxv / vdso_text_base at the entry's stack pointer (LPS b84e73ef). *)
(* Modified by Theorem Labs, 2026-12: module names: Reusable.YP02 and 2 other modules in place of removed files with the same code; Reusable.YK11 and 2 other modules in place of removed files that only loaded them. *)
(* Modified by Theorem Labs, 2026-12: checks by computation run once, as a VM cast in the kernel, not twice. *)
(** Symbolic initial memory for the fixed checksum_fuzzer plain image. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType StackLayout State Run.
From OSSVerify.Proofs.omx_clap_core.fuzz_state.lib.Reusable Require Import YK11 YP0m YP09 YP0l YP08 YP02.
From OSSVerify.omx_clap_core.fuzz_state.images Require Ubsan.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
#[local] Existing Instance YK11.fx0.
Open Scope Z_scope.

Definition zsegs : list Segment := Ubsan.M.loaded_segments.
Definition ztext_start : Z := 0x12d9c.
Definition ztext_count : nat := 14994.
Definition ztbl : ctable := Eval vm_compute in
  (build_table zsegs ztext_start ztext_count TEmpty).
Lemma ztbl_eq : ztbl = build_table zsegs ztext_start ztext_count TEmpty.
Proof. lazymatch goal with |- _ = ?r => vm_cast_no_check (eq_refl r) end. Qed.
Lemma ztbl_ok : table_ok zsegs ztbl.
Proof. rewrite ztbl_eq. apply build_table_ok0. unfold ztext_start. lia. Qed.

Definition zimg : smem :=
  [mkRegion None 0x10000 0x12000 0 0 [mkChunk 0x10000 (CImg 0x2000)];
   mkRegion None 0x12000 0x22000 0 0 [mkChunk 0x12000 (CImg 0x10000)];
   mkRegion None 0x22000 0x23000 0x22000 0x23000 [mkChunk 0x22000 (CImg 0x1000)];
   mkRegion None 0x23000 0x55000 0x23000 0x55000 [mkChunk 0x23000 (CImg 0x32000)]].
Lemma zimg_ok : img_check zsegs zimg = true.
Proof. vm_cast_no_check (eq_refl true). Qed.
Definition zpc0 : Z := 0x12d9c.
Definition zW : Z := 131072.
Definition zss0 (rs two : bool) : sstate := ss0 rs zpc0 Ubsan.M.phdrs zW two zimg.
Lemma z_init_pc_eq : Z.of_N Ubsan.M.init_pc = zpc0.
Proof. reflexivity. Qed.

Theorem z_init_st_ok : forall
  (inp : ProcInput) (mbase sp brk : word) (rnd : EntryDraw)
  (xw : nat -> word) (xd : nat -> list byte) (two : bool),
  valid_sp sp -> valid_argv (in_argv inp) -> valid_envp (in_envp inp) ->
  valid_launch inp -> entry_launch_ok_va Sv48 (mkEntry sp brk mbase rnd) inp ->
  xd UID_DATOM = uid_bytes (in_uid inp) -> xd HWCAP_DATOM = hwcap_bytes (in_hwcap inp) ->
  xd RAND_DATOM = rand_bytes rnd -> xd GID_DATOM = gid_bytes (in_gid inp) ->
  xd EHDR_DATOM = ehdr_bytes inp sp mbase ->
  xd EXECFN_DATOM = execfn_ptr_bytes (ed_top rnd) (in_execfn inp) ->
  (if two then 2 <= length (in_argv inp) else True)%nat ->
  st_ok zsegs (E0 sp (ed_top rnd) (kb_rseq (in_kernel inp)) (in_argv inp) (in_envp inp) (in_execfn inp) xw xd)
    (zss0 (kb_rseq (in_kernel inp)) two)
    (init_machine_state zsegs Ubsan.M.init_pc Ubsan.M.phdrs sp mbase rnd inp).
Proof.
  intros inp mbase sp brk rnd xw xd two Hsp Hva Hve Hvl Hlau Hxd Hxh Hxr Hxg Hxe Hxf Htwo.
  unfold zss0. rewrite <- z_init_pc_eq.
  eapply init_st_ok;
    first [ exact Hsp | exact Hva | exact Hve | exact Hvl | exact Hlau
          | exact Hxd | exact Hxh | exact Hxr | exact Hxg | exact Hxe | exact Hxf
          | exact Htwo | exact zimg_ok | (unfold zW; lia) ].
Qed.

Set Printing Fully Qualified.
Print Assumptions z_init_st_ok.
