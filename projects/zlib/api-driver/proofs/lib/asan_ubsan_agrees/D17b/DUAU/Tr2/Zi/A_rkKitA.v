(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 235a575af8ff13884df95413b040efbb *)
(* pc-inflate (ASan inflate API ring,           item 2): what the reset walks share (inflateResetKeep, inflateReset and
   the API functions that open with inflateStateCheck): the stack-shadow facts of a 16-aligned frame of any size with
   __asan_memset's 4096-byte window below it, the shadow-read helpers, and the reset stores from `last` to `back`, which
   inflateResetKeep and inflateReset's inlined copy run instruction for instruction. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_updwinF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iendF. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require Import A_iinitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

(** [sh_atx E X B a k]: the shadow address of [a] (in the block at [B] with shadow atom [X], [E : id (X = ...)]) is
    [X + k]; [sh_rd H k]: read byte [k] of the zero shadow [H]; [hide] / [unhide]: keep a fact from lia and back *)
Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Ltac sh_rd H k := A_u16.shz_rd H k.
Ltac hide H := let T := type of H in change (id T) in H.
Ltac unhide H := unfold id in H.

(** a frame of [n] bytes below [sp] with __asan_memset's 4096-byte stack window below it: the window's shadow is 512
    bytes, ends at the frame's shadow, and lies below the application memory *)
Lemma shStkF : forall n sp, 0 <= n -> n mod 16 = 0 -> sp mod 16 = 0 -> 17594333495296 <= sp - n - 4096 -> sp <= 2 ^ 47 ->
  Z.of_nat (nshz (sp - n - 4096) 4096) = 512 /\ shadow_of (sp - n) = shadow_of (sp - n - 4096) + 512
  /\ 2147450880 <= shadow_of (sp - n - 4096) /\ shadow_of (sp - n - 4096) + 512 <= 17594333495296.
Proof.
  intros n sp N0 N16 H16 HL HH. unfold nshz, shadow_of, SHB. rewrite !Z.shiftr_div_pow2 by lia. change (2 ^ 3) with 8.
  rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.
(** a block apart from the frame and the window has its shadow apart from the window's *)
Lemma sh_apart_stkF : forall n P len sp, 0 <= n -> n mod 16 = 0 -> 0 <= P -> 0 < len -> sp mod 16 = 0 -> n + 4096 <= sp ->
  (P + len <= sp - n - 4096 \/ sp - n <= P) ->
  shadow_of P + Z.of_nat (nshz P len) <= shadow_of (sp - n - 4096) \/ shadow_of (sp - n - 4096) + 512 <= shadow_of P.
Proof.
  intros n P len sp N0 N16 P0 L H16 S0 H. unfold shadow_of, SHB, nshz. rewrite !Z.shiftr_div_pow2 by lia.
  change (2 ^ 3) with 8. rewrite Z2Nat.id by (Z.div_mod_to_equations; lia). Z.div_mod_to_equations. lia.
Qed.

(** the reset stores from the `last` check to the `back` store (inflateResetKeep         ..        , inflateReset
            ..        ), the state's apartness facts already shown. E / X: the state's shadow address and its atom; Z0:
    the state's zero shadow (897 bytes); b: the state. *)
(* zlib 1.4 (                 ; the 1.4 image, inflateResetKeep         ..         and inflateReset         ..
          ): the same instructions on the 1.4 layout: last 12, havedict 24, flags 28, dmax 32, head 56, hold 96,
   bits 104, next 160 (:= b + 1384), distcode 128, lencode 120, sane 7160, back 7164 *)
Ltac rk_stores E X Z0 b :=
  (* srl ; add ; lb shadow(b + 12) ; bnez ; sw zero -> last *)
  zstep; zstep; sh_atx E X b (b + 12) 1; sh_rd Z0 1; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep;
  (* add ,24 ; srl ; add ; lb ; bnez ; sw zero -> havedict *)
  zstep; zstep; zstep; sh_atx E X b (b + 24) 3; sh_rd Z0 3; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep;
  (* add ,28 ; srl ; add ; lb ; bnez ; li a1,-1 ; add ,32 ; sw -> flags *)
  zstep; zstep; zstep; sh_atx E X b (b + 28) 3; sh_rd Z0 3; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep; zstep; zstep;
  (* srl ; add ; lb shadow(b + 32) ; bnez ; lui a1,8 ; add ,56 ; sw -> dmax *)
  zstep; zstep; sh_atx E X b (b + 32) 4; sh_rd Z0 4; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep; zstep; zstep;
  (* srl ; add ; lbu shadow(b + 56) ; bnez ; sd zero -> head *)
  zstep; zstep; sh_atx E X b (b + 56) 7; sh_rd Z0 7; zstep; zstep; if_false; zstep;
  (* add ,96 ; srl ; add ; lbu ; bnez ; sd zero -> hold *)
  zstep; zstep; zstep; sh_atx E X b (b + 96) 12; sh_rd Z0 12; zstep; zstep; if_false; zstep;
  (* add ,104 ; srl ; add ; lb ; bnez ; sw zero -> bits *)
  zstep; zstep; zstep; sh_atx E X b (b + 104) 13; sh_rd Z0 13; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep;
  (* add ,160 ; srl ; add ; lbu ; bnez ; add a1,,1384 ; add ,128 ; sd -> next *)
  zstep; zstep; zstep; sh_atx E X b (b + 160) 20; sh_rd Z0 20; zstep; zstep; if_false; zstep; zstep; zstep;
  (* srl a2 ; add ; lbu shadow(b + 128) ; bnez ; sd -> distcode *)
  zstep; zstep; sh_atx E X b (b + 128) 16; sh_rd Z0 16; zstep; zstep; if_false; zstep;
  (* add ,120 ; srl ; add ; lbu ; bnez ; lui a0,2 ; addw a0,-1032 ; add ; sd -> lencode *)
  zstep; zstep; zstep; sh_atx E X b (b + 120) 15; sh_rd Z0 15; zstep; zstep; if_false; zstep; zstep; zstep; zstep;
  (* srl ; add ; lb shadow(b + 7160) ; bnez ; li a1,1 ; sw -> sane *)
  zstep; zstep; sh_atx E X b (b + 7160) 895; sh_rd Z0 895; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep; zstep;
  (* add ,4 ; srl ; add ; lb shadow(b + 7164) ; bnez ; li ,0 ; li a2,-1 ; sw -> back *)
  zstep; zstep; zstep; sh_atx E X b (b + 7164) 895; sh_rd Z0 895; zstep; rewrite ?(sxb_small 0) by lia;
  zstep; if_false; zstep; zstep; zstep.
