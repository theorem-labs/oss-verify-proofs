(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-12: made from lib/BothW/AF_huf_w4s3b.v, lib/BothW/AF_huf_w4s31z.v, lib/Common/KXPost.v, lib/Common/KXGoM.v and lib/Lib/LiaTuning.v: variants of their tactics [w4uz], [w4xbw], [w4xbt], [w4shd], [w4apz], [kx_log_z] and [kx_disj_apart], of the closing steps, and one way of [lia]. Those that prove a gap first try the one fact that gives it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From stdpp Require Import gmap.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zstd.huf_decompress.lib.Lib Require Import Tac Arr Bytes ZBridge Walk RunConst Image.
From OSSVerify.Proofs.zstd.huf_decompress.lib.Lib Require Import PropExec Frame.
From OSSVerify.Proofs.zstd.huf_decompress.lib.Common Require Import DrvAgree HufWalkKit2.
From OSSVerify.Proofs.zstd.huf_decompress.lib.Common Require Import KXExec KXSound KXFull KXBridge KXMem KXTac KXGo KXPost KXFoot KXGoF KXChk KXGoM KXCell.
From OSSVerify.Proofs.zstd.huf_decompress.lib.Spec Require Import STree AsanCtrl AsanEmbed.
From OSSVerify.Proofs.zstd.huf_decompress.lib.LibA Require Import ExecF Shadow StepF.
From OSSVerify.Proofs.zstd.huf_decompress.lib.BothW Require Import BImg AF_huf_w4s3b.
From OSSVerify.Proofs.zstd.huf_decompress.lib.Common Require Import RunDraw.
Import ListNotations. Import KXS.
Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.

(* The tactics of this file have names of their own. A file that wants one in place of a tactic of the walk kit says so
   with [Local Ltac]. *)

(* The first summand of a sum. *)
Ltac w4q_base t := lazymatch t with ?x + _ => w4q_base x | _ => t end.
Ltac w4q_in x t := lazymatch t with context [x] => idtac end.

(* Closes a + n <= b \/ b + m <= a with the fact KXGoM.apart whose two bases stand in a and b. *)
Ltac w4q_apart :=
  lazymatch goal with |- ?a + _ <= ?b \/ _ =>
    match goal with H : KXGoM.apart ?A ?N ?B ?M |- _ =>
      let A0 := w4q_base A in let B0 := w4q_base B in
      first [ w4q_in A0 a; w4q_in B0 b; first [ apply (KXGoM.apart_sub A N B M _ _ _ _ H); lia | destruct H; lia ]
            | w4q_in A0 b; w4q_in B0 a; first [ apply (KXGoM.apart_sub' A N B M _ _ _ _ H); lia | destruct H; lia ] ]
    end
  end.

(* For [kx_disj_apart]. *)
Ltac w4q_disj := cbv [zden nth]; first [ w4q_apart | lia ].

(* For [kx_log_z]. *)
Ltac w4q_log zv :=
  let na := eval vm_compute in (length zv) in
  cbn [log_apart_ez log_inside_ez inside]; cbv [ez a_base a_off]; change (length zv) with na; cbv [nth Nat.ltb Nat.leb];
  repeat (first [exact I | split]);
  try (cbn [cells_size csize length]; first [ w4q_apart | lia ]).

(* lia without the equations of div and mod. *)
Ltac w4q_lia1 := zify_prune; zify_noeuclid; Z.euclidean_division_equations_cleanup; xlia zchecker.

(* Drops each mod whose argument is in range, the innermost first. *)
Ltac w4q_mod :=
  rewrite ?Z_to_bv_unsigned; unfold bv_wrap, bv_modulus;
  repeat match goal with |- context [?x mod ?y] =>
    lazymatch x with context [_ mod _] => fail | _ => rewrite (Z.mod_small x y) by w4q_lia1 end end.

(* For [w4uz]. *)
Ltac w4q_uz := w4ez; w4q_mod; lia.

(* The address of a table entry, of the source or of the output lies below 2^47. *)
Ltac w4q_xb tl :=
  lazymatch goal with
  | |- bv_unsigned (edenot ?E ?X) < _ =>
      let b := eval unfold E in E in
      lazymatch b with kx_env (map (Z_to_bv 64) ?zv) ?xs =>
        rewrite (ez_ok zv E (kE_atoms zv xs) X);
        let na := eval vm_compute in (length zv) in
        cbv [ez]; change (length zv) with na; cbv [nth Nat.ltb Nat.leb];
        repeat match goal with
        | |- context [bv_unsigned (edenot E (EAlu ALU_SRL ?x ?s))] =>
            generalize (w4_srltl E x s tl ltac:(w4q_uz) ltac:(lia));
            generalize (bv_unsigned (edenot E (EAlu ALU_SRL x s))); intros ? ?
        | |- context [bv_unsigned (edenot E (EAluw ALU_SRL ?x (ELit 3)))] =>
            generalize (w4_srlw8 E x ltac:(w4q_uz));
            generalize (bv_unsigned (edenot E (EAluw ALU_SRL x (ELit 3)))); intros ? ?
        end;
        w4q_mod; lia
      end
  end.

(* The shadow byte of an access, the access and the gap between them. *)
Ltac w4q_shd tl :=
  lazymatch goal with
  | |- flat ?E (SA (EAlu ALU_SRL ?X (ELit 3)) ?O) _ /\ flat ?E (SA ?B ?k) (elenZ _ (ELit ?n)) /\ _ =>
      lazymatch n with
      | 1 => apply (w4_shd_ap E X B O k)
      | 4 => apply (w4_shd4 E X B O k)
      | 8 => apply (w4_shd8 E X B O k)
      end;
      [ w4q_xb tl | lia | lia | w4q_uz | w4q_uz | w4ez; w4q_mod; first [ w4q_apart | lia ] ]
  end.

(* A gap, from one fact or from the bounds. *)
Ltac w4q_or :=
  lazymatch goal with |- _ \/ _ => cbn [cells_size csize length]; rewrite ?length_map; first [ w4q_apart | lia ] end.

(* The memory of the walk is still open for the program: its stores miss the shadow bytes. *)
Ltac w4q_unp :=
  lazymatch goal with
  | MW : munch ?W ?m ?m' |- unpoisoned ?m' ?lo ?hi =>
      apply (unpoisoned_munch W m m' lo hi);
      [ assumption | exact MW
      | cbn [disjoint_from]; unfold shad, ASHOFF; rewrite ?Z.shiftr_div_pow2 by lia;
        match goal with H : KXGoM.apart _ _ 2147450880 _ |- _ => destruct H; lia end ]
  end.

(* The decoding table is as before: the stores miss it. *)
Ltac w4q_ztab :=
  lazymatch goal with
  | MW : munch ?W ?m ?m' |- ztab_fact _ ?m' ?A ?N _ _ =>
      apply (w4_ztab_munch m m' W A N);
      [ assumption | exact MW
      | cbn [disjoint_from]; repeat (first [ exact I | split ]); first [ w4q_apart | lia ]
      | lia | lia ]
  end.
