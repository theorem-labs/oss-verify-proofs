(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to rc.2's binaries and LPS 2afba80c; the theorem statements are restated in the form rc.2 states them. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/cgif/cgif_file_fuzzer/lib/A/AD2l.v, with its module paths changed and its addresses moved to libreac/fuzz_scene's ASan build. *)
(* Modified by Theorem Labs, 2026-10-29: libreac/fuzz_scene's concrete start-up record B for the asan image, the
   instance of `TfibSyms` (lib/A/AF0m.v:906-930) that lib/A/SceneBCertB.v gives to the start-up certificate.
   Its tables are pre-6's (lib/A/AF0l.v, lib/A/AF0m.v) and its trace
   universe is a Theorem Labs lane's measured one (lib/A/ACej.v). The five
   literals were measured on fuzz_scene.asan (unstripped sha256 6ed872f7cc8c1e42..., stripped 43654a025fd02e1f...,
   by an ELF symtab / .got / PT_LOAD read): each is scene's, none is cgif's.
     as_shadow_cell 0xa37f8 = st_value of __asan_shadow_memory_dynamic_address (.bss, 8 bytes) + 0;
     as_uar_cell    0xa3800 = st_value of __asan_option_detect_stack_use_after_return (.bss, 4 bytes) + 0;
     as_got_shadow  0x9b710 = the only 8-byte word of the image that holds 0xa37f8 (.got); auipc 0x3411c + ld 0x34120
                              (in __asan::Allocator::Allocate) loads it;
     as_got_uar     0x9b768 = the only 8-byte word of the image that holds 0xa3800 (.got); auipc 0x3f198 + ld 0x3f19c
                              (in __asan_stack_malloc_1) loads it;
     as_junk row    (0xa0448, 40) = TFIB_INST + o_comb_stats = st_value of __asan::instance 0xa0198 + 0x2b0 (YG0f.v:207).
   The two .bss cells hold SHADOW_OFF and 1 only after start-up; their values are the start-up certificate's
   cells Tfib_const_abs[49] and [50] (AF0m.v:83-84), not file bytes. *)
(* Modified by Theorem Labs, 2026-10: copied from proofs/libreac/fuzz_scene/lib/A/AD2l.v (donor image sha256 43654a025fd0), with its module paths changed and its addresses moved to reac-pw/fuzz_rate's ASan build. *)
(* Modified by Theorem Labs, 2026-10: proofs/reac-pw/fuzz_rate/lib/A/AD2l.v, derived by derive_y.py: addresses moved from reac-pw/fuzz_rate's asan image (image A) to its asan-ubsan image (image B), the image module Asan -> AsanUbsan; the Modified-by lines above describe how lib/A/AD2l.v was made and quote that file's image-A values; the code below carries image B's values. *)
(* ZERO-MARGIN facts of this record's Tfib_owned_static (AF0m.v:895-902), measured on fuzz_scene.asan, for whoever
   next edits these tables: each is a premise of the entry statement that holds with no byte to spare.
     - trailer window [0x20e00, 0x20e28): the owned row (0x20dd2, 0x2e) ends exactly at 0x20e00, and (0x20e2c, 0x14)
       starts right after the trailer bytes [0x20e20, 0x20e2c) (HRO_TT, proved in lib/A/SceneBCertB.v);
     - placeholder reac_scene_placeholder [0x20e80, 0x23148): the owned row (0x23148, 0x8b8) starts exactly at its
       end. Its length is 8904, the asan_globals descriptor's size; it is NOT the ELF st_size 11136 (0x2b80),
       which includes the 0x8b8-byte redzone, and a range of that length overlaps (0x23148, 0x8b8);
     - the .got word 0x9c388 that holds the placeholder's address (loaded by auipc 0x82bb0 + ld 0x82bb4): the next
       owned row (0x9c390, 0x10) starts exactly at its end.
   MEASURED by a Theorem Labs lane (04:19Z): TFIB_TP 0x5d6798 is tp in all 50 hand-off states of lib/A/AB01.v,
   builtin_tls + 0xc8; TFIB_ERRNO 0x5d66f4 = tp - 0xa4, from __errno_location (0x8af18): mv a0, tp;
   addi a0, a0, -0xa4; ret. *)
(* Modified by Theorem Labs, 2026-10 (--patch, reac-pw/fuzz_rate): the two blocks above record what the DONOR measured on
   libreac/fuzz_scene's asan image; the record below is this file's own, measured on the pinned fuzz_rate.asan-ubsan
   (sha256 c30584a7214902c43e35abebe35194418b7fdefacb6e7ed16fe0492228ec1d14) with the symbols of its unstripped twin
   (a1e5fa55ae27e657ea2719297ec4c037110f10fa9047c3ea7bb6ea7fcb358cb1), by an ELF symtab / .got / PT_LOAD read:
     as_shadow_cell 0xa4f38 = st_value of __asan_shadow_memory_dynamic_address (.bss, 8 bytes) + 0;
     as_uar_cell    0xa4f40 = st_value of __asan_option_detect_stack_use_after_return (.bss, 4 bytes) + 0;
     as_got_shadow  0x9c170 = the only 8-byte word of rate's image that holds 0xa4f38 (.got); auipc 0x32010 + ld 0x32014
                              (in __asan::Allocator::Allocate) loads it;
     as_got_uar     0x9c1c8 = the only 8-byte word of rate's image that holds 0xa4f40 (.got); auipc 0x3d08c + ld 0x3d090
                              (in __asan_stack_malloc_1; also in __asan_stack_malloc_2 at 0x3d21c and _4 at 0x3d3b8) loads it;
     as_junk row    (0xa1b88, 40) = st_value of __asan::instance 0xa18d8 + 0x2b0;
     TFIB_ERRNO = tp - 0xa4, read from rate's __errno_location 0x8c018 (mv a0, tp; addi a0, a0, -0xa4; ret);
     builtin_tls 0x5d7e08, so tp = builtin_tls + 0xc8 = 0x5d7ed0 in the donor's convention.
   Rate registers 57 globals and none of them has an ODR indicator (every descriptor at asan_globals 0xa0a20 holds
   odr_indicator -1), so the donor's placeholder and .got-word items above have no counterpart here. The zero-margin
   facts of rate's own Tfib_owned_static are the start-up layer's (AU/YF0m.v), not this file's. *)
(* Modified by Theorem Labs, 2026-11: internal commit ids in comments replaced by public commits or removed. *)
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib.Reusable Require YZ00.
From Stdlib Require Import ZArith List Bool Lia.
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib.Reusable Require Import YG00 YG01 YG0f.
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib.AU Require Import YF0l YF0m.
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib.Reusable Require Import YF0p.
From OSSVerify.Proofs.reac_pw.fuzz_rate.lib.AU Require Import YCej.
Import ListNotations.
Unset Lia Cache. Unset Nia Cache.
Local Set Warnings "-abstract-large-number".
Local Open Scope Z_scope.
Definition TfibB : asyms := {|
as_code := Tfib_code;
as_inst := TFIB_INST;
as_gp := TFIB_GP;
as_tp := TFIB_TP;
as_tsd := TFIB_TSD;
as_shadow_cell := 0xa4f38;
as_uar_cell := 0xa4f40;
as_got_shadow := 0x9c170;
as_got_uar := 0x9c1c8;
as_errno := TFIB_ERRNO;
as_depot := TFIB_DEPOT;
as_store := TFIB_STORE;
as_ialloc_lo := TFIB_IAL_LO;
as_ialloc_hi := TFIB_IAL_HI;
as_ialloc_w := TFIB_IAL_W;
as_ialloc_flag := TFIB_IAL_FLAG;
as_oom_byte := TFIB_OOM;
as_dhash := tfib_dhash;
as_const := Tfib_const;
as_junk := fun _ => [(ANum 0xa1b88, 40)];
as_owned_static := Tfib_owned_static;
as_zero_shadow := Tfib_zero_shadow;
as_universe := Tfib_universe |}.
Lemma In_of_existsb : forall (t : list Z) (U : list (list Z)),
existsb (fun u => if list_eq_dec Z.eq_dec u t then true else false) U = true -> In t U.
Proof.
intros t U H. apply existsb_exists in H as (u & Hu & Hb). destruct (list_eq_dec Z.eq_dec u t) as [<-|]; [exact Hu | discriminate].
Qed.
Lemma zr_sub_of_b : forall r l,
existsb (fun r' => (fst r' <=? fst r) && (fst r + snd r <=? fst r' + snd r'))%bool l = true -> Exists (zr_sub r) l.
Proof.
intros r l H. apply existsb_exists in H as (r' & Hr' & Hb). apply Exists_exists. exists r'. split; [exact Hr'|].
apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1. apply Z.leb_le in H2. unfold zr_sub. split; [exact H1 | exact H2].
Qed.
Lemma TfibB_ok : asyms_ok TfibB.
Proof.
constructor.
-   cbn [as_owned_static TfibB]. unfold Tfib_owned_static, kImgEnd.
repeat (apply Forall_cons; [cbn [fst snd]; lia|]). apply Forall_nil.
-
apply Forall_forall. intros r Hr. apply zr_sub_of_b.
assert (R : forallb (fun r => existsb (fun r' => (fst r' <=? fst r) && (fst r + snd r <=? fst r' + snd r'))%bool Tfib_owned_static)
(asyms_areas TfibB) = true) by (vm_compute; reflexivity).
exact (proj1 (forallb_forall _ _) R r Hr).
-   intros ly. cbn [as_const as_shadow_cell as_uar_cell as_got_shadow as_got_uar TfibB]. unfold Tfib_const.
assert (A : forall c, In c Tfib_const_abs -> In c (Tfib_const_sym ++ Tfib_const_abs ++ Tfib_const_shadow)).
{ intros c Hc. apply in_app_iff. right. apply in_app_iff. left. exact Hc. }
split; [|split; [|split]]; apply A.
+ apply (nth_error_In Tfib_const_abs 49). reflexivity.
+ apply (nth_error_In Tfib_const_abs 50). reflexivity.
+ apply (nth_error_In Tfib_const_abs 144). reflexivity.
+ apply (nth_error_In Tfib_const_abs 155). reflexivity.
-   cbn [as_zero_shadow TfibB]. unfold Tfib_zero_shadow, kLowMemEnd.
repeat (apply Forall_cons; [cbn [fst snd]; repeat split; try lia; reflexivity|]). apply Forall_nil.
-   cbn [as_ialloc_lo as_ialloc_w as_ialloc_hi TfibB]. unfold TFIB_IAL_LO, TFIB_IAL_HI, TFIB_IAL_W. lia.
-   cbn -[Z.le Z.lt Z.add Z.sub Z.mul Z.pow]. unfold TFIB_INST, TFIB_DEPOT, TFIB_STORE, TFIB_IAL_LO, TFIB_IAL_HI, TFIB_IAL_FLAG, TFIB_OOM, TFIB_TP, kLowMemEnd. lia.
Qed.
Theorem TfibB_syms : TfibSyms TfibB.
Proof.
constructor; try reflexivity.
- exact TfibB_ok.
-   intros ly r Hr. destruct Hr as [<- | []]. exists 0xa1b88. cbn [fst snd]. refine (conj eq_refl _). lia.
-   intros ly. left. reflexivity.
-   exact Tfib_universe_ok.
-   intros t Ht. cbn [as_universe TfibB].
assert (R : forallb (fun t0 => existsb (fun u => if list_eq_dec Z.eq_dec u t0 then true else false) Tfib_universe) DRV_TRACES = true)
by (vm_compute; reflexivity).
exact (In_of_existsb t Tfib_universe (proj1 (forallb_forall _ _) R t Ht)).
-   intros h Hh. cbn [as_dhash TfibB]. destruct h as [|[|h]]; [vm_compute; reflexivity | vm_compute; reflexivity | lia].
Qed.
Definition TfibB_pair : asyms_ok TfibB /\ TfibSyms TfibB := conj TfibB_ok TfibB_syms.
(* Stack-malloc class 8 has no entry in rate's Tfib_code (YF0l.v:15, the `else 0` branch; image B's classes are 1, 2 and 4). *)
Example TfibB_class8 : pc_stack_malloc (as_code TfibB) 8 = 0.
Proof. reflexivity. Qed.
