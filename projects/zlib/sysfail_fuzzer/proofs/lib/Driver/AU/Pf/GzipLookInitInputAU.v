(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith List Bool Lia.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics State.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac RunConst Mem Image Walk Arr Cells.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg ShadowA StackA ArmStmtSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.AsanW Require ABase.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zd Require A_dcKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zi Require A_i2wKitA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Zc Require UncompressInitStmtA.
Import ListNotations. Local Open Scope Z_scope.
Local Notation image:=psegsAUS. Local Notation wz:=(Z_to_bv 64).
Definition version_address:=AddrAUS.d_gzread____str__7.

Lemma version m : mem_inv image m -> glob_shzSAU m ->
  bytes_at image m version_address [Z_to_bv 8 49] /\
  exists vk, u8ro image m (shadow_of version_address) [Z_to_bv 8 vk] /\ addr_ok version_address vk /\ 0<=vk<256.
Proof.
  intros inv (global & _).
  assert (row:In (version_address,4) GlobShzA.ASAN_GLOBALS_A).
  { assert (check:existsb (fun g=>(fst g=?version_address) && (snd g=?4)) GlobShzA.ASAN_GLOBALS_A=true) by (vm_compute;reflexivity).
    apply existsb_exists in check as ([a n] & present & same). apply Bool.andb_true_iff in same as [ha hn].
    apply Z.eqb_eq in ha,hn;cbn in ha,hn;now subst. }
  split.
  - unfold version_address. apply Mem.ro_bytes_at;[exact inv|lia|vm_compute;discriminate|apply ro_bytes_b_sound;vm_compute;reflexivity].
  - destruct (GlobShzA.glob_okA m version_address 4 global row ltac:(unfold GlobShzA.relro_globA,version_address;lia)) as ((v & last & byte_) & _).
    exists v;split;[exact byte_|]. change (v=0 \/ (1<=v<=7 /\ 3<v)) in last.
    change ((v=0 \/ (1<=v<=7 /\ 0<v)) /\ 0<=v<256);lia.
Qed.

Lemma trace L : atraces_okA L -> In [ABase.AMALLOC_PC;AddrAUS.f_inflateInit2_+0x13c] (ABase.al_U L).
Proof.
  intros rows;apply atraces_inA;[exact rows|]. unfold ATRACES_A;repeat first [left;reflexivity|right].
Qed.

Lemma cells m p :
  AddrAUS.img_hi<=p -> wr_at image m p 248 ->
  rw_cells image m (p+136) [C8 (wz 0)] -> rw_cells image m (p+144) [C4 (wz 0)] ->
  rw_cells image m (p+200) [C8 (wz 0)] -> rw_cells image m (p+208) [C8 (wz 0)] ->
  rw_cells image m (p+216) [C8 (wz 0)] ->
  exists j1 j2, rw_cells image m (p+136) (UncompressInitStmtA.ziz_strm0A (wz 0) j1 j2).
Proof.
  intros above writable input count alloc free arg.
  destruct (A_dcKitA.cb_of_wrA m p 248 (p+148) 52 writable ltac:(lia) ltac:(lia) (or_intror above)) as (j1 & first).
  destruct (A_dcKitA.cb_of_wrA m p 248 (p+224) 24 writable ltac:(lia) ltac:(lia) (or_intror above)) as (j2 & last).
  exists j1,j2;unfold UncompressInitStmtA.ziz_strm0A.
  eapply A_i2wKitA.glueA with (A':=p+144);[exact input|change (p+144=p+136+8);ring|].
  eapply A_i2wKitA.glueA with (A':=p+148);[exact count|change (p+148=p+144+4);ring|].
  eapply A_i2wKitA.glueA with (A':=p+200);[exact first|change (p+200=p+148+52);ring|].
  eapply A_i2wKitA.glueA with (A':=p+208);[exact alloc|change (p+208=p+200+8);ring|].
  eapply A_i2wKitA.glueA with (A':=p+216);[exact free|change (p+216=p+208+8);ring|].
  eapply A_i2wKitA.glueA with (A':=p+224);[exact arg|change (p+224=p+216+8);ring|exact last].
Qed.
