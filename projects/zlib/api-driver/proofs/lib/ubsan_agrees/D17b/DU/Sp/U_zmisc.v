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
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Common.Dsl Require DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require AddrU.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import AddrEval.
(* tablify: table AddrU.v md5                                 , map                *)
Import -(notations) DslBytes DslState DslRun.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.ZlibSpec.zmodel Require ZIface ZChecksum ZApiMisc Deflate.
Import -(notations) ZIface ZChecksum ZApiMisc Deflate.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require DslZlib.
Import -(notations) DslZlib.
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr Bytes SysStep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Malloc Require Import MallocRep.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Spec Require Import Stdio.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Sp Require Import USpVm. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import KitFacts. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.DslSpec Require Import VmRep. From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU Require RDriver_iface.   (* PRELRO_LO / PRELRO_HI, qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.D17b.DU.Tr2 Require Import ArmStmtP.   (* LAST *)
From OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees Require KReplay.
Ltac2 kr_t_U_zmisc () := KReplay.lz_vm "##K^I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z00C99OSSVerify6Proofs4zlib:api_driver3lib<ubsan_agrees3Lib3Mem7mem_invC:!sjU4D17b2DU5DUImg5psegs!uB25Logic3and00C56Stdlib6ZArith6BinInt1Z2le!w1>Z03!sD@!w&H1K!w&;4list01I4!tk&9micromega:ZM!s1';!u$%!v6$!wT/!sr80K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01!t|F5!sJF4K!uHL!tA77EnvRing5PExpr!sI8!st13Op203!spE2K!v>A!yl=!}p'2!utF6!t~I1!{l@1!xX<8B!t7&C!{I@CZ!sT$Checker_soundK!~'72eq01!yO=bool!#69-!sF81I!t$;0!ttA=!tt0C!|Y<4f!{D5!t3&or!#60`8bytes_atC;!#61\2Sp7U_zmisc8zerr_ptrC!vR;3app!u$W4Spec5Stdio8to_!u-$!#86V8ZlibSpec6zmodel8ZApiM!u1$Error_m!#6\A2C!#<[?7Z_to_bv!voj:!vo$slackC!xp73not!yP+5Lists4List2In!{=<3nat00!wh<6lengthK!se@2!sEA!{z4Peano2le!#<$?t!s\,!uA%7ListDef6Forall!u'4!uz%8eq_ind_r!~A83and01!|3_;r!z-&_at!vs<:comparison!#38=!sL/2!sLH3!ui86!ui%!~s85False!#=p3!sC%4True!to4!sB/1!t?89!s{$_ind!x-<3ad!sC=6of_nat!sc=pow!wj[5Image@!wl+b!#8?$!sua:!su,!#7@5;ZifyClasses;rew_iff_rev!sQB5mkrel!u{34Znat5Nat2Z6inj_le!#BS?!#<&,!|491!yoH1!#HV<!#EA+!}#96or_i!#<@-!tV92".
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
  split; [cbn; split; [exact L| exact I]|]. cbn [cells_bytes OSSVerify.Proofs.zlib.api_driver.lib.ubsan_agrees.Lib.Cells.cbytes]. rewrite app_nil_r.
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
  ltac2:(KReplay.run1z (kr_t_U_zmisc ()) [] "#&B@p%1p%2p%3p%4p%5p%6p%7p%8p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15!s2%6O1S17O1O1g002;Q10Q11Q15O1S18O1S19O1pB1000g002]S1:g003;g004?S1;f1O2g005GS1<g005bS1=g006>S1>!sl&?f1O2Q1=f1g006\S1@g007:S1AQ!t_'BO2O2Q!t%$7_S1Cg008?S1D!tc$8kS1EQ!s3&9KQ1:!tC&9iS1FQ1:!s?$:Gg00:kS1G!s8';VS1Hg00<5S1IQ1Ig00<US1Jg00=5Q!sN&Q1HQ!sD$Q!s?%YS1K!sB:>=S1L!ts%>hS1MQ1:Q1?O2S1Ng00?KS1Og00@2!s>$3O2S1PO4g00@US1QO7Q!t#9Q!sz$Q1PQ1OQ!s{&BO2S1RO4Q1QO7O7g00A5Q1I!uL$AWS1S!so9!t-Ag00B;S1TQ1N!t$&Q!soYQ1T!tw'>Q1AQ!x6-UO1S1VO2!t/o2!t//WO1S1X!t/qA!t2$!t/&YO1S1Z!t/q!|}$[!u't!u$&\!w5t!t#&]!t#q3O1!swlg00BbS1^O2S1_!tsl@!tsq!sw$!vm,`!t#-!shF!~],!s$88g00C@!sm,JO2S1ag00Cbf0f2g00DTS1bg00DnS1cg00ENS1dO2S1eg00EnS1fQ!s>$FHf0f2O2Q1dO3dg00G4!tU$^f1O3O4S1gi204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!sr$<Q1=Q1?f0!#8W$0Q!#8@$S1hg00GSS1iQ1fQ1:f1Q1?O3Q!s6/V!s62X!s62Z!s62[!s62\!s62]!s62!zY&!s;1^!s62@!sK7`O3!s3,BO3O2!s$7!#<'$pB1123f0f3f1O2i247__arith!vR$4!s~,2!ux22!ux22!ux22!ux22!ux22!ux22!ux22!ux72!ux22!ux72!ux/2!ux>!sY,3!uS23!uS23!uS23!uS23!uS23!uS23!uS23!uS73!uS23!uS73!uS/3!uS<Q1<g00GmS1jQ1;f5g00I2S1kf4O1g00JBS1lQ19g00J_S1mg00KgS1nf4!~r%og00M=S1p!sJ%M]S1qQ18Q!#50$rQ!sX$NCS1s!sX'tO3O3O4!tF%OUS1ug00OnS1vQ19Q1rQ1oO3O1!}%$fg00PES1wg00PdS1x!sI$tO2g00QDS1yQ!s%4g00QcS1zO1!s$/S1{O3!tA%RBS1|Q!sq&oO2Q!sl7!s%7{!sq'}!s,%~!s6&20!t4+2!s'$!vt%!t<&\S23!#6F&!s%>7!sf%4!u,1!s;%5Q!wU%O2Q23!s2&!sy4A!#>E&A!s%-!sD+YO1S26O1S27!t05!t8,8O2!vz$S8S29Q1:!#5Q,^f0!tN$f0Q1@Q!tw$2O2i251bpB0125S2:Q!y-&!z#-f0!z@&4!|G$g00SYS2;!t#$?!s+$h!t0$!z;$8Q1kf1O1Q!z1$Q1mQ1nf!ti&<Q!yz$!y7$mQ1s!s>'=O3O3S2>!yh$Q1uQ!y^+2<!y^,Q1w!xa&2=O2Q!x|&Q!xw+2<O2Q!x#,Q23Q!w=%1!w=-1O1Q!vA%Q!v<%!uh%1!uh/S2?O2i262ERpB1126i271e!v@$7!#9<'Q1?O2!s1'BO2S2@!w=$T7S2A!v&&7Q1kQ1?O1S2B!v-/!s:&CO1S2D!v22!sB$O1S2E!v3%F!v36DO3O1S2G!v64E!v6&S2H!v91D!v9&S2I!v<02B!v8%2B!v4&S2J!v7,2CO3S2KO2S2LO2S2MO2S2N!u]%RS2O!uZ%2BQ2Ff5!~H%UZS2Pg00V@S2Qg00VfS2RO3S2Sg00WLS2TQ2PQ2Q!s+$Pp-0f0g00WhS2Ug00XES2VQ2Ui281cn0112800030!s#$!wG%g00XaS2WQ2Rf0O6Q!s^$Y=S2XQ2Uf0O2S2Yi292H0pB2129i2:1H!sa$:S2Z!{m%!um$eQ!s5$g00Y\S2[Q2Bg00Z9S2\!vS'FO2O!#OJ$ZYQ1`!}e$7O1O2S2]O2eg00[6S2^Q1;Q2FQ2BQ1e!wU$cg00\ES2_!s@$BQ2FO3!#@f$O4O8Q2AQ2GQ2N!t~$Q2U!s%$!u4$!}C$;7_TmpHyp!u'$;f0O1!u@%!u;'`Q2Ge!sl$HQ2MQ1b!xo${O2S2a!s=$IQ2Lg00]NS2b!xr$z!{}&!ur$1@Q27O1S2cO2S2dg00^9S2e!sk$:Q1|Q2\!v5%^^S2fQ1z!s[$b!#Bl$!y]$Q2c!s7&!sj%gO<Q1CQ1DO1Q!#S&+_@S2h!#DF%!#R~$!#EHA_!#Q2+!s~%i!#F$'aQ1g!#C~$!#Cr$!#Ci$Q2df!s7%4O4S2jQ2I!v6%JQ2KQ2AQ1f!z''QO3S2kQ2kQ1b!s:%O2S2lQ2lO4S2mQ2Jeg00_^!#6-,!sb$1:Q2P!za$`?S2n!sr$Ri2<1yi2=2y'!zb$<!zb%1012=!s'$Q2RO3Q2U!#BS$!sq1Q!{}$`eS2o!s6&!s-cR!s%%i2>1xi2?1p!tc$>00031012?!s'$00S2pQ2pQ2Q!sE;qQ2q!sE>rQ2r!sE>sQ2s!sE1112?!s'$00S2tQ2t!sE>uQ2u!sE>vQ2v!sE<!v$,v!s1,u!s1,t!s1,s!s1,r!s1,q!s1,p!vu3n!uf9!v#<!s?c!uN0!s?~!s?,i2@2x'!sE,001112@1012@!|G$O2!#>[&wO2S2xQ2KeO4!s$'!sB$6f5f0f3O7!#4R$f0O1!#FC+4!#H,14!#H,14!#H,14!#H,14!#H,14!#H,14!#H,64!#H,14!#H,64!#H,-4!#H,=!sW'5!uA25!uA25!uA25!uA25!uA25!uA25!uA75!uA25!uA75!uA/5!uA:!#C++7Q1kf6!#C+16!#?_$y!#C+2!s>&z!#Ik'!#?t0y!#C%7z!#C%7y!#C%96!#C%,6!#C%86!#Ek96!wZ%!#Ef%V!#Ef2:!#C|'>O4Q2?O2!#CZ$!#CU3V!#;h%V!#Um%Q!#CM'9Q1kQ1VO1S2{!#CM0!s:$|O1S2}!#CM3V!vT%~O3O3S30!vW6}O3O1S3!vZ5~!#CM&32!v]1}!#CM&33!#CM0{!#CM%{!#CM&34!#CM,|O3S35O2S36O2S37O2S38O2Q!#CH$9Q2{Q30f7Q!#AV+{!#AV'Q2[!s}$!#AL&30!#AL$Q2]!sJ$^Q1;Q30Q2{!#A5'Q!#A0%{Q30O!#A0131Q38Q2`Q31e!s6$2Q37Q!#@G$33Q36Q2jQ33!sB%4Q35Q2mQ34eQ2xQ35!#3~47f0f5!#3~86!}S26!}S26!}S26!}S26!}S26!}S76!}S26!}S76!}S/6!}S<!sU'7!u/27!u/27!u/27!u/27!u/27!u/77!u/27!u/77!u//7!u/8!|x,9Q1kf8!#3Z18!{l$39!#3Z2!s>&:!#3Z839!#3Z63:!#3Z639!#3Z98!#3Z,8!#3Z88!#3Z98!wH%!#3Z%X!#3Z2<!#3ZJX!#3Z%X!#3Z3;Q1kQ1XO1S3;!#3Z0!s:$<O1S3=!#3Z3X!vT%>!#3Z$?!vW6=!#3Z$@!vZ4>!#3Z'A!v]1=!#3Z'B!v`03;!v\%3;!#3Z'C!v[,3<O3S3DO2S3EO2S3FO2S3G!#3Z';Q3;Q3?f9!#3Z+3;!#3Z/3;!#3Z,?!#3Z6?Q3;!#3Z2!s|$O!#3Z2@Q3G!zs'9Q!#]S%@!#Y4,AQ1WO1S3H!#Xu'3IO2S3JQ1rO3S3K!sd7!#Y~&3HO1S3LO1S3M!sb%NO2S3O!sb&P!tH:!tK+!tH$QO1S3RO1S3S!sj%TO2S3U!sj&V!sj9!t>'WO2S3X!sR&Y!u`<!tr%Z!sZ%[O2S3\!sZ&]!uV:!s%+UO1S3^O1S3_!v?'`O2S3a!sg&b!tC=R!sW'cO2S3d!sW&e!t@=AQ!t8%fO1S3g!sb%hO2S3i!sb&jQ1iQ!wZ;!v^'kO2S3l!sX&m!sR:!v&&nO2S3o!sR&p!y@=AQ!wn%qO1S3r!sb%sO2S3t!sb&u!sb76O1S3vO2S3w!sM&x!ye<3f!vL'yO2S3z!sW&{!uh$u!s]=_O1S3|!s`%}O2S3~!s`%40!yP:!sR%41O2S42!sR&3!vv,!y\%3PQ2UO2S44O2S45O2S46O2S47O2S48O2S49O2S4:O2S4;O2S4<O2S4=O2S4>O2S4?O2S4@O2S4AO2S4BO2S4CO2S4DO2S4EO2S4FO2S4Gf0Q4GQ4Gg00aJS4HQ3KQ4FQ2UQ3KQ2T!~b$J!u:$0Q18p-0f0Q1:p-0f1Q2UQ!#[Z%A1zn0112A!#Km%00!s'&i2B;bv_unsignedi2C8bv_is_wfn10112500012012B12C!#7L$S4IQ2WQ1rf0O6S4J!t6$Yi2D2H!#V]$D!sN$9S4!ty$4HQ3PQ4E!u&$P!u&'OQ!sl1L!sl%!#ZN,DS4MQ4E!sf$VQ4D!sf$V!sf'U!sf2N!sf-!tN&Q4D!sc$YQ4C!sc$Y!sc'X!sc2O!tK5Q4C!sc$]Q4B!sc$]!sc'\!sc2P!tH7B!sc$bQ4A!sc$b!sc'a!sc0!tE7A!s`$eQ4@!s`$e!s`'d!tE2Q!tE5S4RQ4@!sf$jQ4?!sf$j!sf'i!sf2S!w77TQ4?Q!y{&>Q2UQ4!s/$4HQ3mQ4=!sx$m!sx'l!sx2U!uE7=!sc$pQ4<!sc$p!sc'o!v#;!uB+VQ4<!sc$uQ4;!sc$u!sc't!tH2W!uB7XQ4;!sf$xQ4:!sf$x!sf'w!tKDYQ4:!sc${Q49!sc${!sc'z!x1D9!u,'8!u,&!to0!t2+ZQ48Q4HQ40Q47!w3$0!t2'~!uW2[!uW7\Q47!sf$3Q4!tV$43!sf&42!uWD]Q46!xX'5!tu$KQ!~%'!t51^Q45!|V'4!sP$YQ!|@0!sz+_Q44!sP$!{y%UQ4M!sM'!sq%`f0O!#Cq$9!s0+D!s:~!s:{!#h%3Q3@!#N6$AQ3F!#NR&BQ3EQ!#gn$2!#H6&=Q2c!#ez$4aQ!#ga3Q2f!#gK%2g!s/+!#gI4Q!#gDO2iQ1OQ!#g9D4a!#g9+Q3B!uF%CQ3DQ2mQ3Ceg00afS4!#i4$wQ3IQ1pQ1:Q3N!s/'T!s/'W!s/'[!s/'`!s/'c!s/'h!s/'!sn+k!s/'n!s/'s!s/'v!s/'y!sA4!#V=$:Q41!sw4!tU+N!v`$:O1O3S4cO3S4dO3S4eO3S4fO3S4gO3S4hO3S4iO3S4jO3S4kO3S4lO3S4mO3S4nO3S4oO3S4pO3S4qO3S4rO3S4sO3S4tO3Q2AQ2S!#i2+2kQ2Z!#jE$4uQ!vV,NQ4tQ!s80TQ4s!s81WQ4r!s81[Q4q!s81`Q4p!s81cQ4o!s81hQ4n!s81IQ4m!s81kQ4l!s81nQ4k!s81sQ4j!s81vQ4i!s81yQ4h!s\4g!s81}Q4f!s8041Q4e!tp4d!v+4c!s81!x?+Q4uQ2xO6!s$IQ3D!#XV49f0f7!#XV88!#V=18!#V=18!#V=18!#V=18!#V=68!#V=18!#V=68!#V=-8!#V=9!sS'9!tu29!tu29!tu29!tu29!tu79!tu29!tu79!tu/9!tu6!#UP+;Q1kf:!#X21:!#H:$!~=%!#X2,!s>&w!#X284v!#X264w!#X264v!#X29:!#X2,:!#X28:!#X29:!w6%!#X2%ZQ!#X21>!#X2JZ!#X2%Z!#X23=Q1kQ1ZO1S4x!#X20!s:$yO1S4z!vS2!sB$O1S4{O3O3S4|!vW6zO3O1S4}!vZ4{!#X2&4~!v]1z!#X2&50!v`04x!v\%4x!#X2&51!v[,4yO3S5!s<$3O2S54O2S55!#X2'=Q4xQ4|f;!#X2+4x!#X2/4x!#X2+4|!#X254|Q4x!#X22!s|$O!#X214}Q55Q1iQ!#RJ8AQ!#SP%56O2S57!#OX$58!sR7!#P`$q!#Q?%59O2S5:!sW&;Q1iQ!s+%!#QE$!#Po$!#R0$!s8/!s>&Y!s2&2UO2S5<O2S5=O2S5>O2S5?O2S5@O2S5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5Gf0Q5GQ5G!#Hq%5!#P$$mQ!#H[/!#K\&5FQ4HQ58Q5EQ2UQ58!#D]%57!#FQAS5HQ5E!sc$;Q5D!sc$;!sc':!#F&05I!#DI55JQ5D!sf'C!sf&!sP0!t8+KQ5!#N8$uQ5BQ2UQ4ZQ5B!#GN%5A!s8$\Q5!#M=$xQ5@!s8$YQ5@!s\'?!s8$XQ5?!s\'!#L9$0Q!#Gn/!tj+LQ5>!sP'=!t-'!#K~$YQ5<!s8$_Q5<!sJ&!#FY%\Q!#FM`S5M!#EXo4}e!{T$~Q54!#EX%50Q53!#EX%1~!$-H+@!#ZK$5N!#E`$5O!#E`81~Q5N!$-,%5NO2!#Ehk!$-$$!sy$!#EpG5O!$-',5PQ50!ua$51Q52Q2mQ51e!#@^/!#C|$56!s/'9!s/3!#Dl4!#E8+!sA5}!#D~3}!#D~,5QO3S5RO3S5SO3S5TO3S5UO3S5VO3S5WO3S5XO3S5YO3S5ZO3!#@X/56Q5Z!s819Q5Y!s84X!#B825W!#B825V!#C$25U!s\4T!s\4S!s84R!#B\25Q!sJ3!#B\;S5[!#BO/52!#BO4;f0f9!#BO8:!#@H1:!#@H1:!#@H1:!#@H6:!#@H1:!#@H6:!#@H-:!#@H7!sQ';!tc2;!tc2;!tc2;!tc7;!tc2;!tc7;!tc/;!tc4!#?I+=Q1kf<!#B'1<!#:4$\!#B'2!s>&]!#B'85\!#B'65]!#B'65\!#B'9<!#B',<!#B'8<!#B'9<!v|%!#B'%[Q!#B'1@!#B'J[!#53%[!#B'3?Q1kQ1[O1S5^!#B'0!s:$_O1S5`!#B'3[!vT%aO3O3S5b!vW6`O3O1S5c!vZ4a!#B'&5d!v]1`!#B''e!v`05^!v\%5^!#B''f!v[,5_O3S5gO2S5hO2S5iO2S5j!#B''?Q5^Q5bf=!#B'+5^!#B'/5^!#B'+5b!#B'55bQ5^!#B'2!s|$!#B'25cQ5!#m{,!#qy$!#j=$!#Ai$!#A>/!sJ%V!s2-u!s\,!#nk%!#AV$]!sD-!s2%!#AV&!#C97!#tK+UO1S5kO!#tK&5lO2S5m!#Br%n!#B<%oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5uO2S5vO2S5wO2S5xO2S5yO2S5zO2S5{O2S5|O2S5}O2S5~O2S60O2S61O2S62f0Q62Q62!#_2%61Q!#dd$61!#^H%60!s8$MQ60Q!#`;$5~!s8$]Q5~!#Bn&}Q2UQ5HQ5}!#A[&|!s8$JQ5|!s8'{!s8$KQ5{!t:&5z!t:&5z!s8$VQ5yQ!#jC$!#j,/!#B9&63Q5y!sb'x!sb'x!#Am&wQ!#Am%w!u0&5v!st$PQ!#kc/!#Am&64Q5v!sP$jQ5u!sb$TQ5uQ!#Bu%tQ!#Bu%t!s8$]Q5s!st$]Q!#jO/!tj+5Q5s!tX'rQ!#C}%r!sb'qQ2UQ65Q5qQ!#Bu%pQ!#Bu%pQ!#CA%oQ!#CA%o!vP$n!t4$U!s/$!#F#$m!#dCAQ!#c2+!#B[7S66!#CmT!s:~!s:?!#DN45c!#Ak$dQ5i!#DN&eQ5h!#c$&1!#DN-!#|t%!$YF%S67!#DX$68!#c:91Q67!#DX%67!#DXs!sy$!#DXG68!#cJ,5e!uh%fQ5gQ2mQ5f!#DU-!#cE3!#aw'!#Dg>!s\+T!s84s!sw3!#ci+!#E3'[!sS4!s8+!#E3-!tC%l!#E<,69O3S6:O3S6;O3S6<O3S6=O3S6>O3S6?O3S6@O3S6AO3S6BO3S6CO3S6DO3S6EO3S6FO3S6GO3S6HO3S6I!#E_13NQ6IQ!#`%16H!#F'26G!#Eq26F!s84E!t$1IQ6D!s81TQ6C!sJ4B!#F'26A!tp4@!s81hQ6?!s81vQ6>!s81[Q6=!t$4<!sJ4;!s81WQ6:!s81}Q69!u`1l!#G,4S6JO6!s$CQ5g!#G;4=f0f;!#G;8<!#EF1<!#EF1<!#EF6<!#EF1<!#EF6<!#EF-<!#EF5!sO'=!tQ2=!tQ2=!tQ7=!tQ2=!tQ7=!tQ/=!tQ2!#D5+?Q1kf>!#Fo1>!#4K$K!|?$!#Fo,!s>&L!#Fo86K!#Fo66L!#Fo66K!#Fo9>!#Fo,>!#Fo8>!#Fo9>!vj%!#Fo%\Q!#Fo1B!#FoJ\!#7T%\!#Fo3AQ1kQ1\O1S6M!#Fo0!s:$NO1S6O!vS2!sB$O1S6PO3O3S6Q!vW6OO3O1S6R!vZ4P!#Fo&6S!v]1O!#Fo&6T!v`06M!v\%6M!#Fo&6U!v[,6NO3S6VO2S6WO2S6XO2S6Y!#Fo'AQ6MQ6Qf?!#Fo+6M!#Fo/6M!#Fo+6Q!#Fo56QQ6M!#Fo2!s|$!#Fo26RQ6!$8F72Q!$4V%6ZO2S6[!#EI$6\Q1iQ!$7&$!#F_%eQ5AO2S6]O2S6^O2S6_O2S6`f0Q6`Q6`Q4HQ6\Q6_Q2UQ6\!#@<%6[!#_=06a!#@?56_Q4HQ3eQ6^Q!$+[$!$+E/!#B;'bQ6^!#C1%6]!sP$jQ!$+//!#C['cQ6]!sz&!#_R$6bQ!#]?K!#?[46Re!vc$SQ6X!#?[%6TQ6W!#]'&}!#?[-26O1S6d!#?Q%e!#]'9}Q6d!#?Q&d!#?Qtd!#?QKe!#]',6fQ6T!ua%UQ6VQ2mQ6U!#?T,6Z!#=t&!#{F4cQ5VO3S6gO3S6h!#=,2cQ6h!#;;3!#vT1c!#[B%!#Yr+Q6V!#9Y4?f0f=!#9Y8>!#7v1>!#7v6>!#7v1>!#7v6>!#7v->!#7v3!sM'?!t?2?!t?7?!t?2?!t?7?!t?/?!t?0!#6S+AQ1kf@!#951@!}u%i!#952!s>&j!#959i!#957j!#957i!#959@!#95,@!#958@!#959@!vX%!#95%]!#952D!#95J]!}-&]!#953CQ1kQ1]O1S6k!#950!s:$lO1S6m!#953]!vT%n!#95$o!vW6m!#95$p!vZ4n!#95'q!v]1m!#95'r!#950k!#95%k!#95's!#95,lO3S6tO2S6uO2S6vO2S6w!#95'CQ6kQ6ofA!#95,k!#950k!#95,o!#956oQ6k!#953kQ6o!#953pQ6wQ!#Xr'!#8a$!#r`%!#X<$!#8y$]!#8s%xO2S6yO2S6zO2S6{O2S6|O2S6}f0Q6}Q6}Q!#VC$6|Q!#VC$6|!#8$&{!s8$TQ6{!#Rq%6zQ2UQ5LQ6!#Uw$uQ6y!sJ$XQ6y!#90&!#U_$RQ6x!#Ss&!#8F$5Q!#n_q6p!#5w$qQ6v!#8Z&rQ6uQ5PQ6r!sB%sQ6tQ2mQ6s!#6;,!$1P+h!#M:2!#M^+!#6V'[!#6M%~O3S70O3S71O3S72!#6W2hQ72!#IX271!#JH270!#753~!#JZ2!#6{2!#7#$t!#7#4Af0f?!#7#8@!#5V6@!#5V1@!#5V6@!#5V-@!#5V1!sK'A!t,7A!t,2A!t,7A!t,/A!t,-!#3y+CQ1kfB!#6[1B!~m$73!#6[2!s>&4!#6[873!#6[674!#6[673!#6[9B!#6[,B!#6[8B!#6[9B!vF-!#6`%!s6%!#6e2F!#6eJ!su&!#6j$!sr'!#6o1EQ1k!sP+1S75!#6t0!s?,6O1S77!#6y3!sG'O1S78O3O3S79!vz67O3O1S7:!v}48!#6~&7;!w$17!#6~&7<!w'075!w#%75!#6~&7=!v~,76O3S7>O2S7?O2S7@O2S7A!#6~'EQ75Q79fC!#6~+75!#6~/75!#6~+79!#6~579Q75!#6~2!s|$!#6~27:Q7AQ!#h`2p!#6~%5AO2S7BO2S7CO2S7DO2S7Ef0Q7EQ7!$$~&7!$$~$JQ7!$Ou$KQ7CQ2UQ4^Q7!$$8$pQ7!$$8$VQ7!$Nw$u!$$8&X!#Gd^7:e!u:$;Q7@!#60%7<Q7?Q6fQ7<!sB%=Q7>Q2mQ7=!#60,!#]F5!$AJ,5VO3S7FO3S7G!#5l2IQ7!#[$03nQ7F!#5l2!#EE37>!#5D4Cf0fA!#5D8B!#4$1B!#4$6B!#4$-B!#4$/!sI'C!sn2C!sn7C!sn/C!sn+!~&,EQ1kfD!#4n1D!|]%H!#4n2!s>&I!#4n9H!#4n7I!#4n7H!#4n9D!#4n,D!#4n8D!#4n9D!v/%!#4i%^!#4d2H!#4dJ^O!%3z'!#4Z1GQ1kQ1^!vL1!s7$O1S7J!#4J3!s?&K!#4E$L!vQ6J!#4E$M!vT4K!#4E'N!vW1J!#4E'O!vZ2!t>%!v[&!tu%!#4O&P!v_/!sN%3S7QO2S7RO2S7SO2S7T!#4T'!u^,7LfE!#4Y+!t2+!#4^,!t9+!#4c'L!#4c6L!vY,!#4h0!t8,!#4m3MQ7TQ2`Q7M!~M%NQ7S!~i'OQ7RQ2jQ7O!sB%PQ7Q!~i$PeQ2xQ7Q!}J5Ef0fC!}J9D!|J7D!|J/D!|J-!sG'E!s\7E!s\/E!s\&!zD,GQ1kfF!|~2F!y>%U!|~3!s>&V!|~:U!|~8V!|~8U!|~:F!|~-F!|~9F!|~:F!uu-!}'&@!#>n7J!}0K@!#>n-@!#>n8I!yH$@!#>U'W!}B1!s?,XO1S7Y!}J4@!#>n,Z!}O%[!vz6Y!}O%\!v}4Z!}O+]!w$1Y!}O+^!w'07W!#>n%W!}E+_!#>n,XO3S7`O2S7aO2S7bO2S7c!}@+IQ7WQ7[fG!#>n,W!#>n0W!}1-[!}17!sJ$!#>n2WQ7[!}#4\Q7cQ!#NnF1!$Bz0!$$b$6\!$#X$7dO2S7eO2S7fO2S7gO2S7hO2S7iO2S7jO2S7kO2S7lO2S7mf0Q7mQ7m!#OB%7l!#OB%7l!#OB%7k!#OB%7k!#OB%7j!#OB%7j!#?X%7i!#?X%7i!#OB%7h!#OB%7h!#OB%7g!#OB%7g!s8$xQ7f!sJ$YQ7f!sn'e!sn'e!s8$PQ7d!s\$4Q7dQ!#c3$!#|I$6\Q!#bu/!#bN&7nQ!$`9~!$`9'!#Ah5\!#5a$]Q7b!#5}&^Q7aQ6fQ7^!sB%_Q7`Q2mQ7_!#Pr]!s/&!$>44!#xK&6Z!#wd,7oO3S7pO3S7qO3S7rO3S7sO3S7tO3S7uO3S7v!#QW5v!#QW3u!#QW3!$[R1cQ7!$[R1[Q7!$[R1vQ7q!sn4!$[R1NQ7!$[R0!uG,Q!$Y&;Q7`!#9j4Gf0fE!#9j8F!#8w-F!#8w'!sE'G!sE/G!sE$!#6P+IQ1kfH!#9<1H!#5'$w!#9<2!s>&x!#9<9w!#9<7x!#9<7w!#9<9H!#9<,H!#9<8H!#9<9H!u^%!#97%`Q!#921L!#92?S7y!#95,`!#90%`!#9'3KQ1kQ1`O1S7z!#8~0!s:${O1S7|!#8y3`!vW%}!#8t$~!vZ6|O3O1S80!v]4}!#8t&81!v`1|!#8t&8!vc17z!#8t%z!#8t&83!#8t,!sq$4O2S85O2S86O2S87!#8t'KQ7zQ7~fI!#8t,z!#8t0z!#8t,~!#8t6~Q7z!#8t3zQ7~!#8t280Q87!#8D+!#8P%u!#8P%!#8h'!s2&!$:d-!$;B-Y!sh-eQ5pO2S88O2S89O2S8:O2S8;O2S8<O2S8=O2S8>O2S8?O2S8@O2S8AO2S8BO2S8CO2S8Df0Q8DQ8!#Q]$PQ8C!#7]%8!$Ro&8!#Q]$XQ8!#Q]&8!#Q]$ZQ8A!#8%%8@Q2UQ7nQ8!$Ro$xQ8!$Ro$YQ8?!sJ'>!sJ'!$x&$KQ8!$RW$!s/$4HQ3VQ8<!tL$3Q8!$w+$jQ8;!s8$cQ8;!s\':!s\$^Q8!$v'$YQ89!s8$_Q89!u<'8!s8$MQ88!s8$e!$7b&RQ!$6N~!$6NI!#9y48!$Pk$81Q86!#9y%82Q85!$5~&0!#uI-5kO1S8E!#uI$8F!$5t90Q8E!#uI%8EO!#uIr!sy$!#uIG8F!$5t,82!u^%3Q84Q2mQ83!$5t-N!#;_3s!#;_,!#<'0!s8,!$5t4!$rD4W!#<X23cQ6:O3S8GO3S8HO3S8IO3S8JO3S8KO3S8LO3S8MO3S8NO3S8OO3S8PO3S8Q!#<b2sQ8Q!s84P!#;N28O!#<>28N!sJ4M!sJ1IQ8L!s81TQ8K!s81hQ8J!s\4!$6S03WQ8H!#=@28!#ZQ1c!$4'%!$3S>Q84!#=A4If0fG!#=A0!#:?&B!#:?+BQ!#9i$2@!{+$B!#9a9BO1S8R!#9a0!s:$SO1S8T!#9a3!#g@$8UO3O3S8V!#9a48T!#9a$W!#9a28U!#9a'X!#9a/8T!#9a'Y!#9a/8R!#9a$8R!#9a'Z!#9a+8SO3S8[O2S8\O2S8]O2S8^!#9a,8RQ8V!#9a-8R!#9a/8R!#9a+8V!#9a58VQ8R!#9a2!s|$!#9a3WQ8^Q2`Q8W!|~%XQ8]!#3^&YQ8\Q2jQ8Y!sB%ZQ8[!}B$ZeQ2xQ8[!xQFn2!%76'211000!s'$!sF~!sFu1!sF~!sFZi2E1CpB212E!w?%i2F2MI!s2$F!s+$7i2G1m!s1$Go").
Qed.
