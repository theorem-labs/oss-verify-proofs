(*                         , r3 of this r2 text (r2:         ): ONE more edit, the dead import of D17b/DU/Sp/USpFrame dropped
   (      USpFrame stays unbuilt on r2;           checked that U_zmisc uses none of its names). Nothing else changed. *)
(*                           r2 text of 11-15                      (             's word       ; placed by       ).
   FORCED (           ): r2 does not link zError, get_crc_table or dsl_step (AddrU has no f_zError, f_get_crc_table,
   f_dsl_step), so these parts are DROPPED (line numbers of the       input), and two r2-image facts CHANGED:
     - l.40: Definition U_ZERROR (AddrU.f_zError: not linked in r2)
     - l.42: Definition U_GETCRCTAB (AddrU.f_get_crc_table: not linked in r2)
     - l.46: Definition U_INFO_LOOP (AddrU.f_dsl_step: not linked in r2)
     - l.47: Definition U_INFO_LEND (AddrU.f_dsl_step: not linked in r2)
     - l.114-120: Lemma get_crc_table_seg (the walk of get_crc_table, not linked in r2)
     - l.190-243: Lemma crc_fold_loop (the 11-15 dsl_step info arm's CRC fold loop (at dsl_step + 0xfc .. + 0x138), not linked in r2)
     - l.258-300: Lemma zError_seg (the walk of zError, not linked in r2)
     - CHANGED zerr_slacks entry 8 ("buffer error"): the r2 UBSan image's 7 bytes after its NUL (                  )
     - CHANGED zerr_rom's upper bound: the 11-15 literal -> AddrU.sec_rodata_hi (the strings lie in .rodata)
   No other statement changed; nothing in       or               uses a dropped name (grep       ).
       /      re-point (From lines and renames only):
     - l.32: Require Import ArmStmtU -> Require RDriver_iface + Require Import DU Tr2 ArmStmtP
     - 1 x urelro_cells0 -> prelro_cells0
     - 3 x U_RELRO_LO -> RDriver_iface.PRELRO_LO
     - 3 x U_RELRO_HI -> RDriver_iface.PRELRO_HI
   by                                         *)
(* reloc14 a1ba4c6c062ce3f31af9cd6b3ee6e806 *)
(* RELOCATED Tgt_checksum_fuzzer_dsl_ubsan -> Tgt_checksum_fuzzer_dsl_ubsan (cross-target law du7): NOT a port output — written directly against the 05+06+07 images on            (the marker only keeps                    from re-porting it). Code literals: zutil.o / compress.o / crc32.o entry points in the law's +8 code zone are AT their 07 addresses here; rodata +0; the z_errmsg pointer table         is a .data.rel.ro address (07 image). *)
(* [comment removed for export]










 *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc Deflate.
Import -(notations) ZIface ZChecksum ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

Definition U_ZLIBVERSION : Z := AddrU.f_zlibVersion.
Definition U_ZLIBFLAGS : Z := AddrU.f_zlibCompileFlags.
Definition U_COMPRESSBOUND : Z := AddrU.f_compressBound.
Definition U_CRC_TABLE : Z := AddrU.d_crc_table.
Definition A_ZVERSION : Z := AddrU.a_compress2_z_1.       (** "1.4" *)
Definition U_ZERRMSG_TAB : Z := AddrU.d_z_errmsg.    (** z_errmsg[10] (.data.rel.ro) *)

(** the ten message pointers as linked in the 07 image, and zError's pick among them *)
Definition zerr_ptrs : list Z := [AddrU.d_lit_zerr_need_dictionary; AddrU.d_lit_zerr_stream_end; AddrU.a___init_libc_2; AddrU.d_lit_zerr_file_error; AddrU.d_lit_zerr_stream_error; AddrU.d_lit_zerr_data_error; AddrU.d_lit_zerr_insufficient_memory; AddrU.d_lit_zerr_buffer_error; AddrU.d_lit_zerr_incompatible_version; AddrU.a___init_libc_2].
Definition zerr_ptr (e : Z) : Z := nth (Z.to_nat (MSG_ERR e)) zerr_ptrs 0.

(* ===================================================================== *)
(** ** reading the pristine relro page / image constants                  *)
(* ===================================================================== *)
(** an image range with no overlay reads as the image (flush cone PlainU0/FlKit.bytes_at_pristine, re-targeted) *)
Lemma bytes_at_pristine : forall (M : word -> option byte) a n bs,
  (forall x : word, a <= bv_unsigned x < a + Z.of_nat n -> M x = None) ->
  image_bytes psegs a n = Some bs -> 0 <= a -> a + Z.of_nat n <= 2^64 -> bytes_at psegs M a bs.
Proof.
  intros M a n. revert a. induction n as [|n IH]; intros a bs HP HI Ha Hn; cbn [image_bytes] in HI.
  - injection HI as <-. split; [lia|]. split; [cbn; lia|]. intros i Hi. cbn in Hi. lia.
  - destruct (seg_rom psegs (wa a)) as [b|] eqn:E; [|discriminate].
    destruct (image_bytes psegs (a + 1) n) as [r|] eqn:E2; [|discriminate]. injection HI as <-.
    pose proof (IH (a + 1) r ltac:(intros x Hx; apply HP; lia) E2 ltac:(lia) ltac:(lia)) as (_ & L & B).
    split; [lia|]. split; [cbn [length]; lia|].
    intros [|i] Hi; cbn [nth_error].
    + rewrite Z.add_0_r. unfold mrd. rewrite (HP (wa a)) by (rewrite wa_unsigned by lia; lia). exact E.
    + replace (a + Z.of_nat (S i)) with (a + 1 + Z.of_nat i) by lia. apply B. cbn in Hi. lia.
Qed.

Lemma ro_CB_pristine : forall (M : word -> option byte) a n bs,
  prelro_cells0 M -> image_bytes psegs a n = Some bs -> RDriver_iface.PRELRO_LO <= a -> a + Z.of_nat n <= RDriver_iface.PRELRO_HI ->
  ro_cells psegs M a [CB n bs].
Proof.
  intros M a n bs HP HI Hlo Hhi. unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI in *.
  pose proof (image_bytes_length psegs n a bs HI) as L.
  split; [cbn; split; [exact L| exact I]|]. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cbytes]. rewrite app_nil_r.
  apply (bytes_at_pristine M a n bs); [| exact HI| lia| lia].
  intros x Hx. rewrite <- (Z_to_bv_unsigned' x) || idtac.
  pose proof (HP (bv_unsigned x) ltac:(unfold RDriver_iface.PRELRO_LO, RDriver_iface.PRELRO_HI; lia)) as E. unfold wz in E.
  rewrite Z_to_bv_bv_unsigned in E || rewrite bv_of_unsigned in E || idtac. exact E.
Qed.

(** image constants in a NON-writable segment, at any (symbolic) address: ro_bytes -> a readable 32-bit cell *)
Lemma ro_C4_of_ro_bytes : forall (m : word -> option byte) A (v : word),
  mem_inv psegs m -> ro_bytes psegs A (cells_bytes [C4 v]) -> 0 <= A -> A + 4 <= 2^64 ->
  ro_cells psegs m A [C4 v].
Proof.
  intros m A v MI RB HA HB.
  split; [cbn; tauto|]. apply ro_bytes_at; [exact MI| exact HA| | exact RB].
  replace (Z.of_nat (length (cells_bytes [C4 v]))) with 4; [exact HB|]. cbn -[le4]. rewrite app_nil_r, length_le4. reflexivity.
Qed.

(* ===================================================================== *)
(** ** the three constant readers                                         *)
(* ===================================================================== *)
Lemma zlibVersion_seg : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 A_ZVERSION) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (ret_pc x1) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_ZLIBVERSION) fc None m (seg_rom psegs)).
Proof. intros until x31. intros K. unfold U_ZLIBVERSION, A_ZVERSION in *. zstep. zstep. zstep. exact K. Qed.

Lemma zlibCompileFlags_seg : forall (Q : machine_state -> Prop) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 zlibCompileFlags_m) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (ret_pc x1) fc None m (seg_rom psegs)) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 x10 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_ZLIBFLAGS) fc None m (seg_rom psegs)).
Proof. intros until x31. intros K. unfold U_ZLIBFLAGS, zlibCompileFlags_m in *. zstep. zstep. exact K. Qed.

(* ===================================================================== *)
(** ** compressBound: "sourceLen + (sourceLen >> 12) + (sourceLen >> 14) + (sourceLen >> 25) + 13" *)
(* ===================================================================== *)
Lemma compressBound_small : forall n, 0 <= n < 2^20 ->
  compressBound_m n = n + Z.shiftr n 12 + Z.shiftr n 14 + Z.shiftr n 25 + 13 /\ 0 <= compressBound_m n < 2^21.
Proof.
  intros n Hn. unfold compressBound_m, wrap64. rewrite !Z.shiftr_div_pow2 by lia.
  change (2^12) with 4096. change (2^14) with 16384. change (2^25) with 33554432.
  change 18446744073709551615 with (Z.ones 64). rewrite Z.land_ones by lia. change (2^64) with 18446744073709551616.
  rewrite Z.mod_small by lia. lia.
Qed.

Lemma compressBound_seg : forall (Q : machine_state -> Prop) (n : Z) (m : word -> option byte) (F : bvmap 5 word) (fc : bv 32)
    (x1 x2 x3 x4 x5 x6 x7 x8 x9 x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31 : word),
  0 <= n < 2^20 ->
  (forall (y11 y12 y13 : word),
     evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 (compressBound_m n)) y11 y12 y13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
           F (ret_pc x1) fc None m (seg_rom psegs))) ->
  evt psegs Q (MS (mkR x1 x2 x3 x4 x5 x6 x7 x8 x9 (Z_to_bv 64 n) x11 x12 x13 x14 x15 x16 x17 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 x28 x29 x30 x31)
        F (Z_to_bv 64 U_COMPRESSBOUND) fc None m (seg_rom psegs)).
Proof.
  intros until x31. intros NR K. unfold U_COMPRESSBOUND in *.
  pose proof (compressBound_small n NR) as [E R].
  (* 1.4: the sum goes to a1, then sltu / neg / or answer -1 on a wrapped sum (the plain side's P_zmisc template);
     under n < 2^20 the sum does not wrap, so a0 is the sum *)
  do 10 zstep.
  lazymatch goal with |- evt _ _ (MS ?r _ _ _ _ _ _) =>
    lazymatch r with
    | context [Z_to_bv 64 (Z.lor ?x ?y)] => replace (Z.lor x y) with (compressBound_m n)
    | _ => idtac "S4-PROBE U_zmisc compressBound regs:"; idtac r; fail 1
    end end.
  2:{ rewrite E.
      assert (SB : n <= n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13 < 18446744073709551616).
      { rewrite !Z.shiftr_div_pow2 by lia. cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]. lia. }
      change 18446744073709551615 with (Z.ones 64). rewrite ?Z.land_ones by lia.
      rewrite ?(Z.mod_small (n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13)) by (cbn [Z.pow Z.pow_pos Pos.iter Z.mul Pos.mul]; lia).
      replace (n + n ≫ 12 + (n ≫ 14 + n ≫ 25) + 13 <? n) with false by (symmetry; apply Z.ltb_ge; lia).
      change (0 + - Z.b2z false) with 0. rewrite ?Z.mod_0_l by (cbn; lia). rewrite ?Z.lor_0_l, ?Z.lor_0_r.
      rewrite ?Z.shiftr_div_pow2 by lia. lia. }
  zstep. apply K.
Qed.

(* ===================================================================== *)
(** ** the CRC table in the image = ZChecksum.crc_tab, and the arm's FNV fold over it *)
(* ===================================================================== *)
Fixpoint crc_tab_romb (k : nat) (i : Z) : bool :=
  match k with
  | O => true
  | S k' => ro_bytes_b psegs (U_CRC_TABLE + 4 * i) (cells_bytes [C4 (Z_to_bv 64 (crc_tab i))]) && crc_tab_romb k' (i + 1)
  end.
Lemma crc_tab_romb_ok : crc_tab_romb 256 0 = true.
Proof. vm_compute. reflexivity. Qed.
Lemma crc_tab_romb_sound : forall k i j, crc_tab_romb k i = true -> i <= j < i + Z.of_nat k ->
  ro_bytes psegs (U_CRC_TABLE + 4 * j) (cells_bytes [C4 (Z_to_bv 64 (crc_tab j))]).
Proof.
  induction k as [|k IH]; intros i j H R; [lia|]. cbn [crc_tab_romb] in H. apply andb_prop in H. destruct H as [H1 H2].
  destruct (Z.eq_dec j i) as [->|NE]; [apply ro_bytes_b_sound; exact H1|].
  apply (IH (i + 1)); [exact H2| lia].
Qed.
Lemma crc_tab_rom : forall j, 0 <= j < 256 -> ro_bytes psegs (U_CRC_TABLE + 4 * j) (cells_bytes [C4 (Z_to_bv 64 (crc_tab j))]).
Proof. intros j Hj. apply (crc_tab_romb_sound 256 0); [exact crc_tab_romb_ok| cbn [Z.of_nat]; lia]. Qed.

Lemma crctab_fold_S : forall k i h, crctab_fold (S k) i h = crctab_fold k (i + 1) (fnv_step h (crc_tab i)).
Proof. reflexivity. Qed.

Lemma crc_tab_range : forall i, 0 <= i < 256 -> 0 <= crc_tab i < 4294967296.
Proof. intros i Hi. unfold crc_tab. apply xtn_range. lia. Qed.

(** fold CLOSED register arithmetic the stepper left symbolic (wrapped negatives: land/shift forms) to literals *)
Ltac zlit :=
  repeat match goal with
  | |- context [Z_to_bv 64 ?e] =>
      lazymatch e with
      | Z0 => fail | Z.pos _ => fail | Z.neg _ => fail
      | _ => let v := eval vm_compute in e in
             lazymatch v with
             | Z0 => change e with v | Z.pos _ => change e with v | Z.neg _ => change e with v
             end
      end
  end.

(* ===================================================================== *)
(** ** the static C strings the arm strlen's and reports: "1.3.1" and the ten messages, as image bytes with strlen's slack *)
(* ===================================================================== *)
Definition zver_slack : list Z := [100;101;102;95;112;114;105].
Definition zerr_slacks : list (list Z) :=
  [[37;115;32;114;101;112;61]; [99;111;109;112;114;101;115]; [100;101;102;95;104;101;97]; [105;110;118;97;108;105;100]; [101;120;112;101;99;116;32];
   [122;108;105;98;0;101;120]; [100;101;102;95;112;117;115]; [105;110;102;111;32;102;108]; [110;97;110;0;105;110;102]; [100;101;102;95;104;101;97]].
Definition zerr_slack (e : Z) : list Z := nth (Z.to_nat (MSG_ERR e)) zerr_slacks [].

Lemma zver_rom : forall m, mem_inv psegs m ->
  bytes_at psegs m A_ZVERSION (to_bytes zlibVersion_m ++ Z_to_bv 8 0 :: to_bytes zver_slack)
  /\ ~ In (Z_to_bv 8 0) (to_bytes zlibVersion_m) /\ length (to_bytes zlibVersion_m) = 3%nat.
Proof.
  intros m MI. split; [| split; [cbv; intros H; decompose [or] H; try discriminate; contradiction| reflexivity]].
  apply ro_bytes_at; [exact MI| cbv; discriminate| cbn; unfold A_ZVERSION; lia| apply ro_bytes_b_sound; vm_compute; reflexivity].
Qed.

Lemma zerr_rom : forall m e, mem_inv psegs m -> -8 <= e <= 3 ->
  bytes_at psegs m (zerr_ptr e) (to_bytes (zError_m e) ++ Z_to_bv 8 0 :: to_bytes (zerr_slack e))
  /\ ~ In (Z_to_bv 8 0) (to_bytes (zError_m e)) /\ length (to_bytes (zerr_slack e)) = 7%nat /\ (length (to_bytes (zError_m e)) <= 20)%nat
  /\ AddrU.img_lo < zerr_ptr e < AddrU.sec_rodata_hi /\ Forall (fun b => 0 <= b < 256) (zError_m e).
Proof.
  intros m e MI ER.
  assert (C : e = (-8) \/ e = (-7) \/ e = (-6) \/ e = (-5) \/ e = (-4) \/ e = (-3) \/ e = (-2) \/ e = (-1) \/ e = 0 \/ e = 1 \/ e = 2 \/ e = 3) by lia.
  destruct C as [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | [-> | ->]]]]]]]]]]];
    (split; [apply ro_bytes_at; [exact MI| cbv; discriminate| cbv; discriminate| apply ro_bytes_b_sound; vm_compute; reflexivity]
           | split; [cbv; intros H; decompose [or] H; try discriminate; contradiction| split; [reflexivity| split; [cbv; lia| split; [cbv; split; reflexivity
           | cbv; repeat first [apply Forall_nil| apply Forall_cons; [split; [discriminate| reflexivity]|]]]]]]]).
Qed.
