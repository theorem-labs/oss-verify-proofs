(* Copyright 2026 Anthropic PBC *)
(* SPDX-License-Identifier: Apache-2.0 OR MIT *)
(* Modified by Theorem Labs, 2026-10: ported to the binaries of release 2026.10.0 and LPS 2afba80c; the theorem statements are restated in the form this release states them. *)
(* Modified by Theorem Labs, 2026-11: made from projects/simdjson/fuzz_element/proofs/lib/B/X_xdefs.v at theorem-labs/oss-verify-proofs@07c9dc0b0c67, with its module paths, addresses and numbers changed; 64 of its 263 lines of code are new or changed and 85 lines of the source are left out. *)
(* Modified by Theorem Labs, 2026-11: copied from lib/asan_ubsan_halts_any_exit/B/X_xdefs.v of this fuzz target, with its module paths changed. *)
                                                  
(* Modified by Theorem Labs, 2026-11: ported to the binaries of zlib/gzio_fuzzer. *)
(* Modified by Theorem Labs, 2026-12: 2 tactic proofs replaced by replay proofs (KReplay) that rebuild the same proof terms; no statement changed. *)
(* reloc_lits: moved to the unpatched link (gzio5a) *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Lib Require Import Tac ImageA.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.Spec Require Import Prelim Stdio.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import Layout. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.A Require Import Shadow. From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only.B Require Import RT_iface D_iface D_defs D_kit D_libiface D_clx FX_Exit I_iodefs X_atexit X_atx.
From OSSVerify.Proofs.zlib.gzio_fuzzer.lib.asan_ubsan_agrees_alloc_forced_only Require KReplay.
Ltac2 kr_t_X_xdefs () := KReplay.lz_vm "##fSI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00C99OSSVerify6Proofs4zlib;gzio_fuzzer3libSasan_ubsan_agrees_alloc_forced_only1B7X_xdefs6XRESTA!tM25Logic3and!tFq3Lib4Step8rw_cells!t+s6ImageA5bsegs!x'>Z!w^I1K!w^;4list02I!u6r5Cells4cell00K!t'~1C!{c@7Z_to_bv!uvB1!tq~!wh?1Z01!zr82ex!vV~ll04!}>rFX_Exit:stdin_file!~Gzgds_at!t'y8!sT$gdsC!#3N7not!ws:q00I!xS?0!zdA;bv_unsigned!uPq8RT_iface9in_ranges!vYy9XREST_FPAI!|yA0C46Stdlib5Lists4List2In!s]=prod!#:`-!sF81C5!s}&6ZArith6BinInt1Z2le!sB<3add!sC<6of_n!z%q!}<,:cells_siz!|7r5D_kitA!#:7&!sP%_nw!v>>tK!#41:1K!#<?;!w744Znat5Nat2Z9is_nonnegI!x['9micromega:ZM!s1';!s`%!uj$00K!sRM2!sR6=Ring!sU+5Psatz06!sOK2!yv<3nat!sEC1!u2N!sR76VarMap1t03!sD@2!sD@1I!sD?!v~75Tauto8GFormula08I!vMC7!sQ'!}~,!su35eKind!~-=uni!t\?4kind!vD8!t|35!sJF4K!uHL!tA77EnvRing5PExpr!z6F3Op203K!usA1!smI5!t_E!t8=!#H?&2!wn<8B!up&!sH6!z{-CZ!sT$Checker_sound!#379q!#@\3!up-bool!#7m>!sF$1!tZA=!tZ0C!{U<4find!#6Vv8!#6M$on!ux9or!#CV:or!#>a-!s@-5False!{v8!xZ2!v:7;ZifyClasses;rew_iff_rev!sQB5mkrel!#@t78!sh%fl!siB6mkapp2!sLB3inj!sI68ZifyInst7Inj_Z_Z!t~EappI!#7&?0!wY<2!#Go~5!#>^x8!#=T%!#?es3Mem5wr_!#@gz!u/&wf!u/w8bytes!u2|;!u2%!t3$!|'23Nat!#D\/5Arith8PeanoNa!sF5!#AL47inj_add!{RB7!}}&C!#8$;length!#3T74True!#=27!t1/9and_morph!~a87iff_sym!uBCiff!#Jkx<!#OK$!sP%!#I3<mulI!tNx5gdesc00!v<9and_ind!sC86eq_!#9qs!te'?!#QU&_!xp%!#7HBeq_iff!#9OD!#4qo1B6D_defs8fp_local!#<vqX_atx6ATX_FP!#PZ69in_or_app!wh9or!x+<9False!sE6!}3,8prod!xQ}8XENV_FPA".
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Record gdesc := mkGD { gd_beg : Z; gd_size : Z; gd_srz : Z; gd_name : Z; gd_mod : Z; gd_dyn : Z; gd_loc : Z; gd_odr : Z }.

Definition gd_cells (g : gdesc) : list cell :=
  [C8 (Z_to_bv 64 (gd_beg g)); C8 (Z_to_bv 64 (gd_size g)); C8 (Z_to_bv 64 (gd_srz g)); C8 (Z_to_bv 64 (gd_name g));
   C8 (Z_to_bv 64 (gd_mod g)); C8 (Z_to_bv 64 (gd_dyn g)); C8 (Z_to_bv 64 (gd_loc g)); C8 (Z_to_bv 64 (gd_odr g))].

Fixpoint gds_at (m : mem) (a : Z) (gs : list gdesc) : Prop :=
  match gs with
  | [] => True
  | g :: gs' => ro_cells bsegs m a (gd_cells g) /\ gds_at m (a + 64) gs'
  end.

Definition ODR_NONE : Z := 0xffffffffffffffff.

Definition asan_gds : list gdesc := [
  mkGD 0x21000 0xc 0x20 0x166a5 0x21080 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21020 0x14 0x40 0x1cacc 0x21080 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21060 0x10 0x20 0x19ef7 0x21080 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21200 0xe 0x20 0x1e965 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21220 0x1 0x20 0x2070f 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21240 0x7 0x20 0x147d4 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21260 0x3 0x20 0x1375a 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x21280 0x3 0x20 0x1d17c 0x212a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x212e0 0x400 0x500 0x1588d 0x22be0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x217e0 0x1000 0x1400 0x18854 0x22be0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22c20 0x1f 0x40 0x1c187 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22c60 0x21 0x60 0x1e965 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22cc0 0x1f 0x40 0x2070f 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22d00 0x17 0x40 0x147d4 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22d40 0x27 0x60 0x1375a 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22da0 0xe 0x20 0x1d17c 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22dc0 0x16 0x40 0x18864 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22e00 0x4 0x20 0x1a5b5 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22e20 0xe 0x20 0x113ac 0x22e40 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22ee0 0x26 0x60 0x18e07 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22f40 0x17 0x40 0x1e965 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22f80 0x1b 0x40 0x2070f 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x22fc0 0x14 0x40 0x147d4 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23000 0x19 0x40 0x1375a 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23040 0x14 0x40 0x1d17c 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23080 0x13 0x40 0x18864 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x230c0 0x1d 0x40 0x1a5b5 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23100 0x24 0x60 0x113ac 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23160 0x19 0x40 0x166ca 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x231a0 0x1a 0x40 0x1fa2e 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x231e0 0x25 0x60 0x113b3 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23240 0x1c 0x40 0x19f16 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23280 0x16 0x40 0x1fa36 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x232c0 0x1c 0x40 0x1dee5 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23300 0x16 0x40 0x1c18c 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23340 0x1e 0x40 0x19794 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23380 0x15 0x40 0x1b9e1 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x233c0 0x17 0x40 0x11b66 0x23400 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23440 0x10 0x20 0x1c187 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23460 0xb 0x20 0x1e965 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23480 0x1 0x20 0x2070f 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x234a0 0xb 0x20 0x147d4 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x234c0 0xd 0x20 0x1375a 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x234e0 0xb 0x20 0x1d17c 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23500 0x14 0x40 0x18864 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23540 0xd 0x20 0x1a5b5 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23560 0x15 0x40 0x113ac 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x235a0 0x4 0x20 0x166ca 0x235c0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23600 0x3e 0x60 0x11b6e 0x24220 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23660 0x3e 0x60 0x1caf3 0x24220 0x0 0x0 0xffffffffffffffff;
  mkGD 0x236c0 0x40 0x60 0x16f17 0x24220 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23720 0x40 0x60 0x15897 0x24220 0x0 0x0 0xffffffffffffffff;
  mkGD 0x23780 0x800 0xa00 0x14f6c 0x24220 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24180 0x80 0xa0 0x11b82 0x24220 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24260 0x1e 0x40 0x1c187 0x24320 0x0 0x0 0xffffffffffffffff;
  mkGD 0x242a0 0x16 0x40 0x1e965 0x24320 0x0 0x0 0xffffffffffffffff;
  mkGD 0x242e0 0x1c 0x40 0x2070f 0x24320 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24360 0x21 0x60 0x1e965 0x24500 0x0 0x0 0xffffffffffffffff;
  mkGD 0x243c0 0x22 0x60 0x2070f 0x24500 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24420 0x1a 0x40 0x147d4 0x24500 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24460 0xe 0x20 0x1375a 0x24500 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24480 0x4 0x20 0x1d17c 0x24500 0x0 0x0 0xffffffffffffffff;
  mkGD 0x244a0 0x27 0x60 0x18864 0x24500 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24560 0x200 0x280 0x12dc7 0x252a0 0x0 0x0 0x604401;
  mkGD 0x247e0 0x100 0x140 0x1f19e 0x252a0 0x0 0x0 0x604402;
  mkGD 0x24920 0x480 0x5a0 0x1d1a6 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24ec0 0x78 0xa0 0x1b9e9 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x24f60 0x74 0xa0 0x14f73 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x25000 0x78 0xa0 0x1e975 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x250a0 0x4c 0x80 0x20213 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x25120 0x13 0x40 0x197b0 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x25160 0x74 0xa0 0x20716 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0x25200 0x78 0xa0 0x1d895 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0xc86e0 0x50 0x80 0x1e96c 0x235c0 0x0 0x0 0x604400;
  mkGD 0xc8760 0xa0 0xc0 0x1979c 0x24524 0x0 0x0 0xffffffffffffffff;
  mkGD 0xc8820 0x20 0x40 0x19f1e 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0xc8860 0x20 0x40 0x1e981 0x252a0 0x0 0x0 0xffffffffffffffff;
  mkGD 0xc88a0 0x20 0x40 0x1c194 0x252a0 0x0 0x0 0xffffffffffffffff ].

Lemma asan_gds_length : length asan_gds = 78%nat.
Proof. reflexivity. Qed.

Notation XS1_LO := 0x7fffc200%Z (only parsing).  Notation XS1_HI := 0x7fffca54%Z (only parsing).
Notation XS2_LO := 0x800110dc%Z (only parsing).  Notation XS2_HI := 0x80011cd6%Z (only parsing).
Notation XS3_LO := 0x80011cd8%Z (only parsing).  Notation XS3_HI := 0x80011cd8%Z (only parsing).

Definition in_scratchb (d n : Z) : bool :=
  ((XS1_LO <=? d) && (d + n <=? XS1_HI)) || ((XS2_LO <=? d) && (d + n <=? XS2_HI)) || ((XS3_LO <=? d) && (d + n <=? XS3_HI)).

Definition odr_okb (o : Z) : bool := (o =? ODR_NONE) || (o =? 0x604400) || (o =? 0x604401) || (o =? 0x604402).

Definition gd_okb (g : gdesc) : bool :=
  (0 <=? gd_beg g) && (gd_beg g mod 8 =? 0) && (8 <=? gd_srz g) && (gd_srz g mod 8 =? 0)
  && (gd_beg g + gd_srz g <=? SEGTOP_A) && (gd_srz g / 8 <? 0x10000)
  && in_scratchb (SHB + gd_beg g / 8) (gd_srz g / 8) && odr_okb (gd_odr g)
  && (0 <=? gd_size g) && (gd_size g <? 2^64) && (0 <=? gd_name g) && (gd_name g <? 2^64) && (0 <=? gd_mod g) && (gd_mod g <? 2^64)
  && (0 <=? gd_dyn g) && (gd_dyn g <? 2^64) && (0 <=? gd_loc g) && (gd_loc g <? 2^64).

Lemma asan_gds_ok : Forall (fun g => gd_okb g = true) asan_gds.
Proof.
  assert (H : forallb gd_okb asan_gds = true) by (vm_compute; reflexivity).
  rewrite forallb_forall in H. apply Forall_forall. exact H.
Qed.

Lemma gd_okb_spec : forall g, gd_okb g = true ->
  0 <= gd_beg g /\ gd_beg g mod 8 = 0 /\ 8 <= gd_srz g /\ gd_srz g mod 8 = 0 /\ gd_beg g + gd_srz g <= SEGTOP_A
  /\ gd_srz g / 8 < 0x10000
  /\ ((XS1_LO <= SHB + gd_beg g / 8 /\ SHB + gd_beg g / 8 + gd_srz g / 8 <= XS1_HI)
      \/ (XS2_LO <= SHB + gd_beg g / 8 /\ SHB + gd_beg g / 8 + gd_srz g / 8 <= XS2_HI)
      \/ (XS3_LO <= SHB + gd_beg g / 8 /\ SHB + gd_beg g / 8 + gd_srz g / 8 <= XS3_HI))
  /\ (gd_odr g = ODR_NONE \/ gd_odr g = 0x604400 \/ gd_odr g = 0x604401 \/ gd_odr g = 0x604402)
  /\ 0 <= gd_size g < 2^64 /\ 0 <= gd_name g < 2^64 /\ 0 <= gd_mod g < 2^64 /\ 0 <= gd_dyn g < 2^64 /\ 0 <= gd_loc g < 2^64.
Proof.
  intros g H. unfold gd_okb, in_scratchb, odr_okb in H.
  repeat match goal with H : _ && _ = true |- _ => apply andb_prop in H; destruct H end.
  repeat match goal with H : (_ <=? _) = true |- _ => apply Z.leb_le in H
                       | H : (_ <? _) = true |- _ => apply Z.ltb_lt in H
                       | H : (_ =? _) = true |- _ => apply Z.eqb_eq in H end.
  repeat split; try assumption; lia.
Qed.

Definition XREST_FPA : list (Z * Z) :=
  [(0x624e88, 0x624e90); (0x624f88, 0x624f8c); (0x624fa8, 0x624fb0); (0x625410, 0x625418); (0xcd120, 0xcd128); (0xcd210, 0xcd218); (0xcd218, 0xce6c8); (0xce710, 0xce711); (0x604400, 0x604401); (0x604401, 0x604403)].
Definition XENV_FPA : list (Z * Z) :=
  [(0x6043d0, 0x6043d1); (0x6043d4, 0x6043d5); (0x624d90, 0x624d98); (0x624e90, 0x624e98); (0x604c70, 0x604c74); (0x624d68, 0x624d90)] ++ XREST_FPA.

Definition XRESTA (m : mem) : Prop :=
  rw_cells bsegs m 0x624e88 [C8 (Z_to_bv 64 0x75b90)]
  /\ rw_cells bsegs m 0x624f88 [C4 (Z_to_bv 64 0)]
  /\ (exists (cdt thr sec : byte) (tm1 : word),
        rw_cells bsegs m 0x624fa8 [C1 cdt; C1 thr; C1 sec; C1 (Z_to_bv 8 0); C4 tm1])
  /\ rw_cells bsegs m 0x625410 [C8 (Z_to_bv 64 0)]
  /\ rw_cells bsegs m 0xcd120 [C8 (Z_to_bv 64 0xcd038)]
  /\ rw_cells bsegs m 0xcd210 [C8 (Z_to_bv 64 0xcd128)]
  /\ stdin_file m /\ rw_cells bsegs m 0xcd300 [C8 (Z_to_bv 64 0xcd218)]
  /\ gds_at m 0xcd330 asan_gds
  /\ (exists v : word, bv_unsigned v <> 0 /\ rw_cells bsegs m 0xce6c0 [C8 v])
  /\ rw_cells bsegs m 0xce710 [C1 (Z_to_bv 8 0)]
  /\ (exists o1 o2 o3 : byte, rw_cells bsegs m 0x604400 [C1 o1] /\ rw_cells bsegs m 0x604401 [C1 o2]
                              /\ rw_cells bsegs m 0x604402 [C1 o3]).

Definition XCOREA (m : mem) : Prop :=
  (exists tid : Z, 1 <= tid < 2^31 /\ rw_cells bsegs m 0x604c70 [C4 (Z_to_bv 64 tid)])
  /\ (exists (fin : byte) (p1 p2 : list byte), atx_ph m fin p1 p2)
  /\ XRESTA m.

Definition XENVA (m : mem) : Prop := XCOREA m /\ rw_cells bsegs m IN_CB [C1 (Z_to_bv 8 0)].

Lemma gds_at_agree : forall gs m m' a, gds_at m a gs ->
  agree_on (fun x => a <= x < a + 64 * Z.of_nat (length gs)) m m' -> gds_at m' a gs.
Proof.
  induction gs as [|g gs IH]; intros m m' a H AG; [exact I|]. destruct H as [H1 H2]. split.
  - apply (ro_cells_agree bsegs m m' _ _ H1). apply (agree_sub _ _ _ _ AG). intros x Hx. unfold gd_cells in Hx.
    cbn [cells_size csize Nat.add] in Hx. cbn [length]. lia.
  - apply (IH m m' (a + 64) H2). apply (agree_sub _ _ _ _ AG). intros x Hx. cbn [length]. lia.
Qed.

Lemma XREST_locA : fp_local XREST_FPA XRESTA.
Proof.
  ltac2:(KReplay.run1z (kr_t_X_xdefs ()) [] "#'K3p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q!sJ%:O1S1;O1S1<pB1000Q19Q1<i201xpB1120g002]S1=f1O1g004:S1>g004US1?g0063S1@f2g007PS1A!tc/7nS1B!tw-B!s+'BQ!s>,!s/5!s2%!uD$O1S1CO1S1D!s4%!s8%E!s1,F!s1,G!sI,O1S1Hg008SS1Ig0093S1Jg00:PS1Kg00;mS1LQ18Q!t~-!t[4B!u#1!u62!w3&M!tC/!s$:2!vV$<SS1NQ1JO1O3S1OO4Q1>Q1?Q1@f2!tV1!v#2BQ!u\'S1P!s/'Q!t+'S1RQ1IQ!uU$=3S1SQ!uP$g00>PS1TO2S1UO1Q!tI-V!tI$g00>nS1WQ1;!s%$!s/89!s%$!tr$6!tr7BQ1PO1S1X!uf/S1Y!t`+?HS1Zf3O1!s8%Q1Zf2!s3/1!s3-!u/$:Q1TO2O1S1[!s?'Sf0!u7/O3S1\O3S1]O3S1^O3S1_O4i213tm1pB0121O2i223sec!s5$2O2i233thr!s5$3O2i243cdt!s5$4O2!wO<!wR2!up2EO!xY4S1`!s3/a!u9'KQ1UO1S1b!wN/c!xq>!tK2!|S;C!t6%d!tA,eO1S1f!tS/g!s3/h!t`-!{g5!}P22Q!sp/!s$-2!yg1i!u?AB!s54!ts$j!tf/k!s3/l!tsC!uI0m!t]3n!{F'@eS1o!z-%!w,@!t%/!td&S1pO!uj0S1q!tdC!u:0r!td3s!td'BFS1t!vE9BQ!tE5ug00CcS1vO3!u=$!}L+>g00EBS1wg00E[S1xg00F5S1yg00FSS1zQ18f0O2S1{Q1TO3O1S1|!u}&3!u}:!#5I4!s2%d!t`/}!s3/~!s3-20!vA+!}i1S21O4O2i251v!}'$5!}'MBQ!t?/!t8'2!s,%3!t?'[!t;/4O4Q!#5/>!tG'5!x{@!tY8!s2+D!tb3!tr55O1S2!#<q$27!#5V1!t{,8!|K/!t`%BQ!s]'9!#6$1!s],:O4!u<3BQ!tA%;!sb%<!sb,!wS2=O4O2O2i262o3!wV$6O2i272o2!s4$7O2i282o!#6L$8O2!s$7Q19g00G=g00H^S2>Q1{O2S2?Q1xQ1<f4f1O1f5f1O1O3!#??$i291apB1129Q1=f3O1!s>%f0!u@&4Q1HQ!#;`05Q1RQ!#:P%Q!#:KL9Q1YQ1_O4!#8^&!#8W&!#8P&!#8I45Q1aQ!#7:05Q1hQ!#5405Q1lQ!#3h%Q1of5!#3c-5Q1qQ!~G&Q1tf5Q1uQ!}o6Q!}>+6Q20Q!|'%!{~55Q23Q!{3L8Q27Q!yd18Q29Q!y@-8Q2<Q!xl'!xf'!x`'!xZA!sy'6!wVY:!wVU6!wV56!wV56!wV26!wV/6!wV26!wVD7!wV?6!wVP9!wV59!wV29!wVYQ19Q!|v+8!|v$9!|v/!|q,7!|q48!x-Y=!x-U9!x-59!x-59!x-29!x-/9!x-29!x-D:!x-?9!x-P<!x-5<!x-2<!x-[!wAO>!wAU:!wA5:!wA5:!wA2:!wA/:!wA2:!wAD;!wA?:!wAP=!wA5=!wA2=!wAW!|G0<!|G$=!|G9;!|G/!wqL@!wqU=!wq5=!wq5=!wq2=!wq/=!wq2=!wqD>!wq?=!wqP@!wq5@!wq2@!wqY!su'>!v@5>!v@5>!v@2>!v@/>!v@2>!v@D?!v@?>!v@PA!v@5A!v@2A!v@U!{10@!{1$A!{19?!#8R3@!vp5A!vp5A!vp2A!vp/A!vp2A!vpDB!vp?A!vpPD!vp5D!vp2D!vpW!ss'B!v'5B!v'2B!v'/B!v'2B!v'DC!v'?B!v'PE!v'5E!v'2E!v'S!ys0D!ys$E!ys9C!ys4D!v[5E!v[2E!v[/E!v[2E!v[DF!v[?E!v[PH!v[5H!v[2H!v[U!sq'F!un2F!un/F!un2F!unDG!un?F!unPI!un5I!un2I!unQ!yI0H!yI$I!yI9G!yI4H!vF2I!vF/I!vF2I!vFDJ!vF?I!vFPL!vF5L!vF2L!vFS!uY$J!uY/J!uY2J!uYDK!uY?J!uYPM!uY5M!uY2M!uYO!xw0L!xw$M!xw9K!xw/ofL!v1/M!v12M!v1DN!v1?M!v1PP!v15P!v12P!v1Q!sm'N!uM2N!uMDO!uM?N!uMPQ!uM5Q!uM2Q!uMM!xV0P!xV$Q!xV9O!~O4P!u}2Q!u}DR!u}?Q!u}PT!u}5T!u}2T!u}O!u8$R!u8DS!u8?R!u8PU!u85U!u82U!u8K!x50T!x5$U!x59S!x5/tfT!uhDV!uh?U!uhPX!uh5X!uh2X!uhM!t~:W!t~?V!t~PY!t~5Y!t~2Y!t~I!wf0X!wf$Y!wf9W!#Qi1!uV4Y!uV?Y!uVP\!uV5\!uV2\!uVK!sg'Z!tPP]!tP5]!tP2]!tPG!v~0\!v~$]!v~9[!#4u3\!u$P`!u$5`!u$2`!u$T_!u$$`!u$7yQ1yg00J>S2@Q1JO1!s6&^S2Ag00K5!sI%O2S2Bg00KUS2C!s9%f3f2O4Q2>O3S2Dg00L5S2Ef4f1O2S2FQ2Eg00LQS2Gf2g00LnS2Hg00MNS2If!$'<$2f4O2S2J!uO&ff3f4O4S2Kg00NoQ1@fgfff4f5f!$,E$>Q2Ef5Q1{O2g00PUS2LQ1{Q2Gf5Q2HQ2If6!s~%S2MO2O2f:f1g00Q1S2N!u'%!w8$!s/%>Q2AQ2BQ!uF+1f0!uF&!t8&1Q!#ut$3O2S2OO2Q2LQ2Of0!#3$$i2:2hi!w6$:O2i2;2lo!s4$;S2Pf9Q!tA,!t84:!t83:!t8&2O2S2Q!t8&Qf0O2S2R!xU+:f8g00QKS2S!sx39f8!sx19!sx&!v'$T!sx&Tf!|\$f5g00QfS2UQ2If7O1O1Q2EQ1T!vc&!s8$O2!u5'!s%+Ig00RKS2Vg00S7S2Wg00ScS2X!yJ%TLS2Y!s1%U5S2ZQ!s%$g00UTS2[!#st$\O1S2]O2Q!s[$Q!sV$Q2\O2!s1'[O2S2^O3O3g00V3S2_O2Q1IQ2VQ2W!s\1ZQ2]O1S2`!su3ZQ!t=$2Q!so%Q!sj%NQ2VO1!s7%@!s2$g00V_S2a!s[$a!u0%W=S2bQ1yf4O2!zv$W[S2cQ1yO1O4f1!sN%Q!sI%5O2f3Q!sD+O4g00X9S2d!s7$g00XWS2eg00Y;S2f!s;'YfS2gg00ZES2hQ2hg00ZeS2ig00[ES2jQ!sQ&Q2gQ!sG$Q!sB%iS2k!sB:\MS2l!u6%]8S2m!wt$!|i$ng00][S2oQ!s<&2!$3Y$2S2p!t~$^BS2qO7Q!t&9Q!s}$Q2pg00^bS2rg00_IS2s!s<$n!s{'B!s~+1S2tO2O3S2uO4Q2qO7O7g00_lS2vQ2hO1Q2e!t79!tN@uQ!u8,B!u8+w!t1&Q!t&`!s|%!~B$x!t5$n!s}4j!s}V!sr%p!sr+!v~AQ2rQ!uF+O7O8O8O8g00`N!s],iO2S2yg00a0f0!zZ$abS2zg00b<S2{g00b\S2|O2Q1xQ!s6$c<f0f2O2Q2|O3dg00ch!uc$Tf1O3O4S2}i2<4__ffpB212<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x!#~0$?i2@4__x!#4K$@i2A4__x!#~h$Ai2B4__x!#iZ$Bi2C4__x5!s4$!#4b%!s%->Q2Ef3f!}i$Lf1Q2Gf3f4!#Bg%2EQ2Gf4!||%!s6$f2f!#?|%!s]$4!s]%!sH$O2!#:}'!s+/12?!s+$@!s+$A!s+$B!s+$Cf0!#5L%9O1O1f8f:Q2Of;f2f5f6O8i2D7__arith!uy$Di2E4cstr!s4$EO4!s$$2i2F2Ha!uU$F!s+$9g00dGS2~!uW,5f0!tx%0Q!#:=$!sO$0fgffO3eO7i2G1H!s:$Gi2H2H!sF%Hi2I2H!w8%Ii2J3Hin!s3$Ji2K1A!s1$Ki2L2cs!s2$L!#8y$!s+$;!w#&!#=q+Q2DQ2FQ2JQ2K!#<d'4f5O4!vV8!v\'K!s+$L!s+$:!s+$;Q2S!sg&_!$&n4_!#y6&S30Q1!#tvNc!#p'JS31!t>0!#hz$S32!s<0!#bC$S33!s<0!#\6$S3!u$%of_O!sr1!#Q,$S35!s<$tf_!#L4&S36!uE'!#G_3`!#G_4S37!s~/!#D6%S38!#D9Gb!#D94b!#D91b!#D9FS39O2S3:O2S3;O2S3<O2S3=O2S3>O2S3?O2S3@O2S3AO2S3BO2f0!xA$!$6,4!$Fz03CQ1OQ1Hg00edS3DQ1x!#?{-Q1HQ3CO4S3EQ3EO3g00f>S3F!sM4R!t9-BQ!$EJ,3GO4S3H!sd$Q!s_6Y!tr7!$DS03IO4S3J!si<a!$<N3!$B9-3KO4S3L!sd<hQ1mO4S3M!sH<lQ1rO4S3N!sH<r!tP4!$;3-3OO4S3P!sd;23!$7q&!$:I$3QO4S3R!sU<7Q29O4S3S!sH<9!sw'!$8-$3TO4S3U!x/+XS3VO2!s$3Q2zQ2BQ3EO2O3!#Er%3EQ2>O3e!#BX&!#BT&!#Ag&Q!#A^%!#;a?g00g5S3!#I'$HO2S3XQ2oQ3X!#<F'yQ2}!#:\$!#:P$!#:G$Q2E!{%$HO2f0!#7_$g00gXS3Y!#9G$Q1HQ2HQ!#E|&!s%$!xh+S3ZO1S3[O2S3\Q3C!#9|&!{|'5O1S3]O2S3^!sD$S3_g00hCS3`!ve'EQ1yf0!}9$0!s4%!uD%hhS3aQ2Ef1f0O2O1i2M1y!sM$M!sS%S3bQ3\Q3^g00iFS3c!y>'!s%-2G!t+/!s19!sJ$!sS$z!tH%ilS3d!tV+jOS3eQ2G!tV&4O2i2N1m!sc$Ni2O1!#9[$OS3f!vg%!sn%!vp$Q3[Q3]g00k3S3gg00kXS3h!tm-!vy$!te93h!so&2Hf0O!#8-&0S3iQ3ZQ3]!sD&!v|%jO<S3kOBQ3CQ3C!sA'CO2O<!yl`Q!#F?$3XQ!yp%!t<%lO3!yr$W!t4+!yzB3_!yr'O4!yl1IQ1O!ya$2!so$ef[O8Q2SQ30Q3Bf0Q1RQ3GQ1VQ1Rg00l7S3m!}?&3EQ3H!}P/3H!s7$S3n!s:-J!sK3L!s73M!s73N!s73P!s73R!s73S!s73U!s7&!~`4S3oO2Q3DQ3nQ3o!~l'HO2!#N,$!~n%H!~nf!wd&1RO2S3p!wu$p!~iGR!sY$!wu'Q!~d,R!wv$`O1S3qO2S3rQ3G!~M,!#:8$4O1S3sO2S3t!sD$S3uQ!~H=3bQ3rQ3tQ!}q_3f!u&%!}+'RO2Q3qQ3sQ3gQ!|zLiQ2`Q3s!|G'!u9$vO<OBQ3GQ3G!s>'G!|_lp!|L'!t9$w!|_0G!|_Fu!|_5R!|_'V!|_'GO2efW!|_&1Q3A!#E5Md!#E5HS3x!si&3xO2fS!t&Hf!t&C!siEgQ!$]k&Q1Zf4O1Q1^O3!sx;!unNh!#G}Jf0!sm?i!tn06!tn<!sg<j!sg07O!$`2,3O1Q1]O3!sv5!u^Nl!u^U!sd4!t_'9!tl/5!tl6!se3m!se0:!se/6O!$by2\!sr$!st+!uZNp!uZO!s['o!tj0<!t]/8!s3/4!tj0Q2N!tdKs!tdIf=!sz:!sq-r!tz0@!{lB!#eA%!so7q!so0?!u^/;!z+<f5!sv$!w74!s`'>!sm/!xS5!xF2f1!$C6$3I!sN,=!s[/!y|5!s3%!$hf,!$Z2/!s$'S3y!s~$!#>w-J!#>w2JO3S3z!#>w0!s:${!#>z0J!#>z2J!#>z2J!#>z2J!#>z2J!#>z2J!#>z2J!#>z5S3|O2S3}O2Q3mQ3zQ3}Q3DQ3{Q3|!#?-&J!#?-$!#?0+J!#?0mYO2S3~Q2oQ3~!#?0FY!sY$!#?05YQ3[O2S40Q3I!#?$+Y!#E3$41!s<$S42!#>x@40Q41!#>xcYQ1Y!#>x&Y!#H~&Q!#Gp$IQ3I!#>7&I!#>7k~Q!#Ge1I!#>+D42!#>+4Y!#>+%3y!#>+&IO2ef0O8!#_P%4i2P1C!ue$Pi2Q1!$pl$Q!#L5$n201100001012112000!v8%Gi2R2c!#by$R!sRES2c!~k%S!sRET2c!#`'$T!sR=Q2SQ32Q3@f0Q1aQ3KQ1c!s/$!}s/L!}s3LO3S43!}s1!s:$4!}s1!s:$5!}v1L!}v3L!}v3L!}v3L!}v3L!}v3L!}v4S46O2S47O2S48!}y%43Q48!s/$4Q47Q3DQ45Q46!~&'L!~&'!~+,L!~+naO2S49Q2oQ49!~+Ga!sY$!~+6a!~+&:Q3K!~+,a!~+&;!s<$S4<!~+B:Q4;!~+daQ1a!~+'a!~+2KQ3K!~+'K!~+k49!~+3K!~+F<!~+5a!#I2&c!~+'KO2efO!#I2%3Q3?f0!#_+$Q1iQ1h!{x1M!{x3MO3S4=!{x1!s:$>!{x1!s:$?!{x1!s:$@!{{1M!{{3M!{{3M!{{3M!{{3M!{{2S4AO2S4BO2S4CO2S4D!{~&=Q4D!s/$>Q4C!s/$?Q4B!|/$@Q4A!|/'M!|/,!|1,M!|1nhO2S4E!|1$E!|1Gh!sY$!|16h!|1&FQ1m!|1,h!|1&G!s<$S4H!|1BFQ4G!|1dhQ1!#\F&1h!|111mQ1m!sB'm!|1lE!|12!t%$!|1CH!|15h!|1'i!|1&1mO2efK!|1&4Q3>f0!#gm$Q1nQ1l!|11N!|13NO3S4I!|11!s:$J!|11!s:$K!|11!s:$L!|11!s:$M!|41N!|43N!|43N!|43N!|40S4NO2S4OO2S4PO2S4QO2S4R!|7&IQ4R!s/$JQ4Q!s/$KQ4P!s/$LQ4O!|@$MQ4N!|@'N!|@/!|B,N!|BnlO2S4S!|B$S!|BGl!sY$!|B6l!|B&TQ1r!|B,l!|B&U!s<$S4V!|BBTQ4U!|BdlQ1l!{~'l!|B2rQ1r!sB'!t`$W!|EjS!|E3!t+$!#l<C4V!|H5l!|H'n!|H'rO2efG!|H%!#w|%3=Q1WQ2@Q1;O1S4YQ4YQ1WQ!s/E?Q1@fe!v$$I!%8r$lQS4ZQ3Zf4!$3X$1JQ1b!s/34Z!#mi0!s%-3Z!#r5+!#m}%4[f3!ss5!t4%2!s?82!s%~!s%{4[!uo3!s$~!s$0S4\f1!vf,S!%5h,B!s%y!%BFF!s$=2O1S4]!x\Q4\O!u`$^!sx7S4_f0!$:[$!%?|'4`!s,%a!s,%b!#64$S4cO3S4dO4i2U2j!#Wd$UO2i2V2j!#MO$VO2i2W2j!#M1$WO2i2X2j!#Lk$XO2i2Y2j!#3j$YQ1of`O1fC!|~QgQ1rQ4dO!tL+!tF'!t@'!t:'!szNh!}z+!|g&5O2S4eQ4c!#ZC'!t7<Q1ofdO1f0!t8Hj!t837O2!t5B!s{Ek!s{38O2S4f!#4/>4[f4O2Q!xH'!tN=Q1ofh!uU>!#c[&!tO1:O2S4g!tOB6!tOB!t=<n!t=3;O2S4h!t=B7!#6D:3O2Q!{P%!tZ;Q1ofl!u{5!#a/&!t[1=O2S4i!t[B9!t[6e!tT<!tB3q!tB3>O2S4j!tBB:!uw;6!s?84\f2O2Q!~i%!tf7Q1ofp!v4+!#f_&!tg1@O2S4k!tgB<!tN6f!t`94!t`:Q2NQ!~KE!vd1x!#3PJ!s-$YfA!t3I!t&$w!v#3EO2S4l!#3XG!#iu$!t-Av!t-3DO2S4m!w/B!wT$n!~TF!#jN$!tH8u!tH3CO2S4o!tHB?O2S4p!sB4h!}/B!#k-$!tM/t!tM3BO2S4q!tMB!|-$r!sB4g!sT7\f6O2S4s!{`>f1fDQ1rQ3O!tY0AO2S4t!tYB=!}<;9!}<;5!s?+!#>6-4_!#@E$!#lb2!s$,S4!wr$!#Or/PO3S4v!#Ou0!s:$w!#Ou0!s:$x!#Ou0!s:$y!#Ou0!s:$z!#Ou0!s:${!#Ou0!s:$|!#Ox0P!#Ox2P!#Ox2P!#Ox,S4}O2S4~O2S50O2S51O2S52O2S53O2S54Q3mQ4wQ53!s/$xQ5!#P8$yQ51!s/$zQ50!s/${Q4~Q3DQ4|Q4}!#P/&P!#P/0O3S55!#P4&P!$\o$56eS57!#LQ`4XQ2oQ4!$9QGrQ1r!#P/,1>g00mnS58!{n+4uO4g00oMS59!s;+!#L`$4uO1O1!#Lx+!s>'!yV&!|?>!|5Gs!zO92!zOA!#F>$Q3OO2f0Q!u>%!#4w-!#3K=!#3A6!s83!|;$7!|;;3!tjB4!w#$10gS5:!s_'!#6N=n!tM63Z!#:i7!tf$8!tf;4!}{B5;O1g012FS5<!#9P&g013cS5=Q5;!xR$!xl%x!xT4l!u6=ZQ4[fA!t|6i!u699!u6;5!xbF!zD;!vQ$F!tS5!tu2B!tu6j!tu9:!tu;6!w,C>!z\-!$j|'5:Q5>O1Q!wA%zQ1rQ5=!u40G!u4DCO!#8?9?!yB;;!u;;7!w2D!xz'{!w29H!t|DD!tc6k!tu9<!tu;8!y%H!#^/+rQ2Hg015ES5?Q3ZQ!s+24[Q!s>9\Q5?Q2`!s2$_!$fU$5@O2S5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5IO1S5JO2S5K!xf$!t_-GQ3]!s+31AQ16O1S5L!sF=!$Mw'BQ14O1O1S5!#UF%S5N!sQ$s!sQ1!%^+$t!#T>,5OQ1TO2S5PO2S5QO2S5RO2S5SO2S5!s?$UO2S5VO2S5WO2S5XO2S5YO2S5Z!u=$S5[!#aS@5KQ5Z!#aScrQ1rQ4WQ5JQ5Y!$>rQ5I!sZ$cQ3h!s%&!s`'g015\S5\!sh&2HQ2Gg016<S5]!$I5%3jQ5HQ5X!sf8Q!sa1Q!s\0GQ5W!s\UFQ5V!s\K4[Q5L!#dE%5LO2S5^Q5EQ5U!tEUDQ5T!s\UCQ5S!s\UBQ5R!uYL\Q5N!uY'NO2S5_Q5AQ5Q!sgK!$D_$3vQ5@Q5P!tEL_Q5O!tE'!{L$`Q2[Q1T!#hS&TO2OB!s$6<OBQ3OQ3!sc'!|1%aO<g016_S5bQ1>Q1xQ3hg017FS5cQ1;fIO2S5dQ3ZO3S5e!#>[$7fS5fQ1>Q!s+%!sZ$Q!sU%EO2S5gQ4[O3S5h!sJ9AO2S5i!sy&j!sJ9=O2S5kQ4\O3S5l!sJ99O2S5mQ4_O3S5nQ5fO2S5oO2S5pO2S5qO2S5rO2S5sO2S5tO2S5uO2S5vO2S5wO!$cD$xQ!}\%5dO1S5xQ3]O3S5y!t@,!tF+!sN&gO1S5zQ5LO3S5{!sH7iO1S5|!sp&}!sH7kO1S5~Q5NO3S60!sH7mO1S61Q5OO3S62!uR%63O2S64O2S65O2S66O2S67O2S68O2S69O2S6:O2S6;O2S6<g018BS6=Q5eQ5wQ5yQ6;Q3`!yu'xQ3hO1Q2H!tD%O1!z9%g018k!tW+f1!sI$f0O1O3!sZ%f1f0O3g019H!$Ww%!#cy$!$YJ&6>Q5dQ5x!za'xO2!|o+O<Q6=Q5fQ5vQ5fQ6:Q3aQ5fO1!s='u!s=$9!s=0hQ5tQ5{Q68!u4@6>Q5gQ5z!tF'zO2!#44%5^!tF,s!t/$7!t/0jQ5rQ5}Q66!t/DiQ5|!t/'|!uO8q!t/$5!t/0lQ5pQ60Q64!t/DkQ5~!t/'~O2!#3k%5_!t/,o!t/$3!t/0n!s:$2Q5f!t/DmQ61!t/&61O2!#3U%5`O<!sx'O6!s$5f2O4Q6<Q2U!}2&!y~$?O!%$[,6?!$~F$!sH'?O2S6@!sH0@!sH1DO2S6A!sH0A!sH+d!s>+!yX$!s[+NO2S6B!s[0B!#u%$!#vqeX!$<R&l!s/=WQ!#:q%!sRLN!sR,w!s@1OO2!#x'&T!#T#2!s$'!$2y,OO2S6C!#S:B5[!#S2&i2Z5cstr3!s5$Zi2[!s5$2!s5$[i2\!s5$1!s5$\i2]!s5$!sb%]!s+$Ei2^3Hw!s9%^!#L-@I!#GzCE!#Gz5t!#Gz8=!#Gz:9O!#SaJei2_3_H!#BK$_i2`2_!$x@$`i2a2Hw!s2$a!$?/&1!$?/,00!$?[+!sF=!$A_-!#^O%P!#^U'!$@'-0!$@W2!s+$V!sLHW!sLHX!sLHY!sL=Q2SQ35Q3<f0!#`^&sQ1qQ!#[,h!{H&qO2S6D!#[8Iq!$+A7q!$+A$6E!#Km/q!$+A$6F!|0&G!#Il@6EQ6F!#IlcqQ1q!#BP&q!$>h1OQ3OQ5a!$+6h6D!$+6'!~ZE6G!$+'4q!}c's!|+/f?!$5M%6Q3;g019kQ1vf`f_Q1uf;Q1!%=Y%Q1uQ1{O2Q!%=U&Q1ug01;NS6!$qV$7O1S6IQ2HQ5cg01;kQ1vO2S6JO1O2O2S6KO2O2f3f1!%<T%2PQ1r!%<`=Q1r!%<a1!sV$QO2Q!%<N-Q3OQ2SQ56!sJ-!%<&'!uY$O2g01=I!u;&2TO2S6L!sF&6KO2Q3FQ4vQ54O2Q!s?&Q!s?%55i2b2!#3A%b!|Q%f0O5Q56eg01=fQ3hQ6JQ3h!vC,2QO2S6M!sm&!vF$Q6HQ!v9$!$q4$!s$%!st$Of0Q4^g01>BO!u7$!tg+!s_1Q4^O1S6NO2S6!{A$PO2O2Q!#Hy$!t;+6PO2S6Q!#FO$!tQ8!&2m'!#T3'6!vi$S6S!s,%TQ6=Q6MQ6Q!sg:!{f,6RO1S6UO2S6VO2S6W!w-$?h!se$MQ2zp-0Q6MO2Q1x!s1%Q6MO3eO3!}M-L!|`0L!s=&3aQ2L!$wT&!sC$!#E'%!t]$Q!|}&!xy$6PQ6W!}{du!x$$!}{%uO2Q6OQ6V!s|96H!s|E!sJ$!tQ$!#Mw$!$xQ%Q3eQ6H!$xL+!sT$N!xw%Q6I!xY$!#Bo$IO2Q6NQ6U!#VEQ4^Q6!$n~&!xH$<!#OX%6!|Y$6T!sm$!#4:2bQ1y!%7o$!#4<&!%=&9!%<BU!#8B%uO2S6XQ2oQ2x!#4j'!#5J?xQ2r!#5P&Xg01@N!su,!v>$!s1&R!#Af%!s{%O!%>@`4!tqU!#72'O7O8!#76:!wh$?!v$$!#3-%f0O2S6Y!%9Q$!}4%!#4o'!%<C+!#4m$!%;Y-f0!%JC%4O2f1O!#CI$Di2c3Ha!#8@$c!s+$F!%;+&!tI$!%:~%Q!%:y'!tH+K!#4:'0f`f_O3eO6Q2SQ37Q3:Q1!%636a!%632S6Z!sP&6ZO2f7!sW3c!sW,!s>$w!#Pe&T!&ET%!sN&dQ2!&DU,!$eX04!tZ9e!%7g4f0!t0-O!t01g!t004!t02!$hQ+!t0-h!t03f5Q2S!t1,!wT%5O2!t8?5!t8/S6[O4f1f8!#BA%6[Q20!#BAo2!ys$\!#BAH20!#BA620!#BA%]!#BA-20!#BA%^!#BA%_!#BAA]Q6^!#7Db20!s%$z!uP'!#BA}\!#BAN!%,`42!%En%Q6[!#BA/!#J@%!uL$Pi2d2H!&LZ$d!#HX'0!#K<8!z0&!$ck@8Q39f0Q23Q3QQ24!s/$!$$r-R!$Qf2RO3S6`!$$o0!s:$a!$$o0!s:$b!$$o0!s:$c!$$o0!s:$d!$$o0!s:$e!$$o0!s:$f!$$r0R!$$r2R!$$r'S6gO2S6hO2S6iO2S6jO2S6kO2S6lO2S6m!$Qr$6`Q6m!s/$aQ6l!s/$bQ6k!s/$cQ6j!s/$dQ6i!s/$eQ6hQ3DQ6fQ6gQ!$${%R!#Sz4!$$z&R!$R0l23O2S6n!yt$n!}RF23!sY$!}R63!y}$!%Y%%1S6oO2S6pQ3Q!}_,!%?J$!%S{$6q!sA$S6r!}dBpQ6q!}dd3!s%$z!uh'Q6o!tY'!%/nR!uW%!sd+!#B~%!uM'O<S6sOBQ3Q!{^$!#BH$Q!$\[j6n!#@I&!ve,t!#Y{/Q!$\kD6r!#3%4!x&%IQ24!#3%&QO2ef3O!%K#Hc!%K#4c!%K#1c!%K#DS6u!t&&6uO2f2!tCBe!tC5e!tC2e!tC?!t&?fQ!&XP-3!#>32!sM-!t>0f!t>=!vfHg!uI5g!t12g!%NgF!%122>!#>u+!uM-!#>>1v!tE/h!tE2h!tE7!t06i!t006!vW;i!t,$8!t,+i!t,5!vOHk!vO5k!u02k!t%'S6w!vRF!t$0!u?+8!vI1x!t?4!sP+!#CE/S6yO4Q!tF%!sW,l!t%09!sW1z!t%/lQ29Q!w_%!s6'<!uR$O2!v=Ho!v=5o!v=2o!yfK!sT$n!u10;!u11{!t64!vG%!t6,6yO!&Jl/p!sK$z!sK+p!sK$!uf$!uTFs!uT5s!uT2s!uTPr!t]${!sd1!u:$!%4l>!tJ'v!t]5v!t]2v!t]E!$KG$!t2;u!wF0C!|m;u!tF2u!tF=!%6E/!sf't!t50B!t5;t!{`0>!sM3!sJ'!tI3f9!%a%+s!t80A!yg1|!xI4!sP+=!sP1}O4S6~!w}0zO4S70O2!&HM%9Q6|Q27!#E[0S!#E[2SO3S71!#E[0!s:$2!#E[0!s:$3!#E[0!s:$4!#E[0!s:$5!#E[0!s:$6!#E[0!s:$7!#E[0!s:$8!#E^0S!#E^%S79O2S7:O2S7;O2S7<O2S7=O2S7>O2S7?O2S7@!#Ea$71Q7@!s/$2Q7?!s/$3Q7>!s/$4Q7=!s/$5Q7<!s/$6Q7;!s/$7Q7:Q3DQ78Q79!#Ej&S!#rf6!#El&S!#Elm7O2S7AQ2oQ7A!#ElF7!sY$!#El57Q6oO2S7BQ29!#E_+7!#Ax,7C!sA$S7D!#E_@7BQ7C!#E_c7!s%$z!u['!#E_-6sOB!}o$9!sG'!te$E!#Djh7AQ!#DZ0!t+%F!v|C7D!#D]47!#P`&|!#D]%29O2ef5!#k{$6~Q70!&RA$3TQ6}!s/$!},/U!},3UO3S7G!},1!s:$H!},1!s:$I!},1!s:$J!},1!s:$K!},1!s:$L!},1!s:$M!},1!s:$N!},1!s:$O!}0&PO2S7QO2S7RO2S7SO2S7TO2S7UO2S7!sI$W!}0&GQ7W!s/$HQ7V!s/$IQ7U!s/$JQ7T!s/$KQ7S!s/$LQ7R!s/$MQ7Q!s/$NQ7P!}9$OQ3V!}9'U!#|y8!};'U!};%S7X!yKa7F!}3$F!}3G9!xn$!}369!}3&YQ3T!}3,9!}3/Z!sA$S7!$@[A7YQ7!$@[c!|j%7E!}'43TQ3!$9X&!t]%\!}'jF!}'2!t+%]!}'D[!}'59!}''}!#Nb&TO2ef1O8!|z,zQ2<Q!xii!#3'%<O2S7^!xtJ<!xt8<!xt&_!xt0<!xt/`!v7&a!xtB_Q7`!xtd!&om$z!uU'!x|:!xql^!xq+!xfFa!xf5<!xf'z!xf0!$'g/i2e2C!$:H$ei2f2C!#BI$f!#`YBi2g2C!#t{$g!#`_6!#a,36!#a,<!sL-7!sLH8!sL=!uP,!s$/i2h1R!v=$hi2i2A!sm%ii2j3ODR!s3$ji2k3CP!&$J$k!$/fBi2l3FL!sm%l!sSEm3GDS!s3$m!vKCi2n4SINU!s4$n!t%Eo3SI!#vs$o!t%Ep3SO!t$%p!t$Eq3SE!sS%q!sSEr3OF!vZ%r!sSEs4LIB!%MX$s!sTEt3EX!t%%t!sSEu3AT!&,h$u!sSEv2m'!s2$!#i6$Ng01A1Q2>Q1=O2eo").
Qed.

Lemma XREST_FP_sub : forall r, In r XREST_FPA -> In r XENV_FPA.
Proof. intros r H. unfold XENV_FPA. apply in_or_app. right. exact H. Qed.

Lemma ATX_FP_sub : forall r, In r ATX_FP -> In r XENV_FPA.
Proof.
  ltac2:(KReplay.run1z (kr_t_X_xdefs ()) [] "##]yp%1p%2p'2g00K5g00F5S10Q10O2S11g00J^S12Q11f0g01BOO3g01CjQ!sB$8SS13!s1%KUS14Q!s`$g007PS15g0011S16Q!s%'g007nS17!s4$7!s%-!sI,!s54!s;&g001VO1!s$%S18!s1'!s5%9!s5/!s;':!s,%;O1O1Q15!t$$!s3$O4S1<Q!u/$Q!u&'!sG$!tO+!sa&=!sa/=!sa'>!sa=!u82!uS+7!s;1!s/+8!u+5?!s,%@!s8,A!sE/B!t<17Q!sE/O4S1C!tlO!s+%?O!tP0D!s3,!t;4D!t;1E!t;F!xP2!s5%!ww8F!tE67Q!s=,O4S1G!t@@!w42@!t45Q1BO4S1Hg00<SQ11O1O3!s$,S1Ig00H^S1Jf1g00edS1KQ!{e%1Q1IO3S1L!s6,JO3f0g00f>S1Mg00E[S1N!tl$<f1O3S1OQ1MQ!s9&H!s9%P!s9-C!s9%Q!s9-E!s9%Rg00fXS1SO2!s$%!sI-<f2O3!t#0!s61C!s62E!s6%!sq+g01DHS1T!sv,!up$U!sy0!s9$V!s|0!s9$W!t#0!s9$X!t&+S1Y!sE$!sq/>f3!t\&!sa%X!sB-G!sB+V!tn-!ue%Ug01=fS1Z!tr%!s+$!uy-0O3S1[!u%0!s9$\!u%0!s9$]!u%0!s9$^Q!vx2!wo/>f1!td&!w_%R!u$0!sB'P!u$2i201HpB1120i211rpB0121S1_!u,/Q1<O3S1`!u-/!s:&a!u//!s:&b!u0/!s:&c!tF$S1dO2S1eO2S1fO2Q1TQ1`Q1f!sW$!t,/>!s]$!s7$!st%c!uD/!sC,a!uE0S1gO2S1h!sr$K!s+$gg00abS1i!u@%O2O3S1ji222H0!ub$2!tM$T!sq$eQ1h!s/$j!sA$0!s8$T!tQ$d!sA$b!sA'2!s8$T!tf$S!sA$c!s\-Sg01DdS1kQ1hf0O2!s>%f0O6!sc%!s0+!s:94f0f3O7!t7'YQ!{[,Hf4O3S1l!w</!s9%m!w;/!s9%n!v;&S1o!x</f4!|v0>!s6+!si%n!w0/!sB+l!{P4lQ!{K&HQ!yD3HO3S1p!s:-H!s:&q!u-/!s:&r!u//!s:&s!yD&tO2S1uO2S1v!yD&pQ1v!sW$!t,/>!s]&w!s:$!sw%s!u=/!sF&x!s:$q!t'&yO2S1zO2S1{O2S1|O2S1}O2S1~!t+$K!s+$}f0O3!wP'v!tQ$qQ1uQ1~Q1qg00l7S20!sP%Q20Q1wQ1|!s/$rQ1{!s/$sQ1z!s/$xQ1y!s}$q!yJ$!zP%HO2!#7p-!yX'u!t8$rQ1t!t8$rQ!t351K!t3%f0!sa-2!sX$T!tD$S!sa$sQ!tn>1K!tn%!sj'!tO,SQ1kQ1~!z|V5f0f4O7i232H1!s:$3Q1o!{&-Cf5O3S2!#5o-E!s9%2!w`%2!z]/<f5!zm2!s6&!sg%2!#9Y-G!sR2H!s6%!zw121!zw'C!zw4CO3S24!sh/!s:&5Q!zw0!s:$6!u7/!s:&7!u8&8O2S29O2S2:!zw%24Q2:!u#$!t,/>!s]&;!s@$!sw$27!uG/!sF$!s=$5!#:M+2<O2S2=O2S2>O2S2?!s{$K!t2$>!zn-2:!tH$5Q29Q2?!s/$0!sK%!s/$;Q2=!s]$6Q2<!zN'C!zN'S2@!xz&29!sm$6Q28!sm$6Q!sA&2Q28!sA$7Q1S!sA$7!sA'!yX'2?!yXV6f0f5!#5V'23!yR-Ef6O3S2A!t,$!y:-6!y:2!s61C!s6'2A!yD0!sL1H!s6%!yD2A!yD'E!yD4EO3S2B!yD1!s:$C!yD1!s:$D!yD1!s:$E!yD&FO2S2GO2S2H!yD&BQ2H!u#$B!yD1!s]$I!s@$!sw$2E!yD1E!u^&C!#8I&2JO2S2KO2S2LO2S2MO2S2N!s~$K!t5$M!yG/H!tK$CQ2GQ2N!s/$0!sK%!s/$IQ2L!s/$DQ2K!sf$EQ2J!yP'E!#4x+S2O!yR'G!sx$DQ2F!sx$D!sx61K!sx%!#4w12F!sa$E!yr$N!t:$O!yr1N!yrV7f0f6!yr&3!so$!#E#,7O3S2!#Fh-H!s9%!#Fh-C!s9%!#B<-E!s9%S!}X-T!wL$!sq/>f7!wb&!sa$2!z~/G!sB+Q!z>4PQ1k!sQ-<f8!{Q2!s61Cf8O3S2!#FI-E!s9%!#G<-G!s\2H!sI%W!tL2S2Xf1!w%&2Q2T!wW$W!tw$!t/$2!#F~&S2YQ2X!sB$!t{19!t{2!s61Cf9O3S2Z!t{0!s9$!#GI-G!s\2H!s6%!tx2\f2!x{'Q2Y!tx$!s~$2[!|s&]Q2\!s:$!tp1:!tp2!s61C!s62Ef:O3S2^!tm0!sI1H!s6%!tm2_f3!vg,]!tm$^!{@$_!s/$!tb1;!tb2!s61C!s62E!s62G!s62H!s6%!t_0f4!vK+1Sg01EC!#QN&!#=,$!wF/>f0!sv&!#KY$!us1!sB'\!t02!t+$1!s|'!uV0!#Rd'f1f0O4S2`!uf1Q!s72C!s73E!s73G!s73H!s7&!uk16O2i241b!tj$4i251a!s1$5f;O5!#3OG6!s0&3!sN6!s:2i267_TmpHyp!s;$6f0O1pB2122Q1LeO3O5!#TA&g01EeO3e!t=%!vX%o").
Qed.

Lemma XREST_FP_incb : forall lo hi, In (lo, hi) XREST_FPA -> hi <= IN_CB \/ IN_CB + 1 <= lo.
Proof.
  intros lo hi Hin. unfold XREST_FPA in Hin. unfold IN_CB. cbn in Hin.
  repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.
Lemma ATX_FP_incb : forall lo hi, In (lo, hi) ATX_FP -> hi <= IN_CB \/ IN_CB + 1 <= lo.
Proof.
  intros lo hi Hin. unfold ATX_FP in Hin. unfold IN_CB. cbn in Hin.
  repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
Qed.

Lemma XENVA_resume : forall m m', XENVA m -> agree_on (fun x => in_ranges XENV_FPA x /\ x <> IN_CB) m m' ->
  rw_cells bsegs m' IN_CB [C1 (Z_to_bv 8 0)] -> XENVA m'.
Proof.
  intros m m' ((TID & (f & p1 & p2 & ATX) & REST) & IC) AG IC'.
  split; [| exact IC']. split; [| split].
  - destruct TID as (t & Ht & C). exists t. split; [exact Ht|]. apply (rw_cells_agree_nw bsegs m m' _ _ C).
    intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG. split; [| unfold IN_CB; lia].
    exists 0x604c70, 0x604c74. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| lia].
  - exists f, p1, p2. apply (atx_ph_agree m m' f p1 p2 ATX). intros lo hi a Hin Ha. apply AG. split.
    + exists lo, hi. split; [exact (ATX_FP_sub _ Hin)| exact Ha].
    + pose proof (ATX_FP_incb lo hi Hin). lia.
  - apply (XREST_locA m m' REST). intros a (lo & hi & Hin & Ha). apply AG. split.
    + exists lo, hi. split; [exact (XREST_FP_sub _ Hin)| exact Ha].
    + pose proof (XREST_FP_incb lo hi Hin). lia.
Qed.

Lemma XENVA_incb : forall m, XENVA m -> rw_cells bsegs m IN_CB [C1 (Z_to_bv 8 0)].
Proof. intros m [_ IC]. exact IC. Qed.

Lemma INCB_fpA : in_ranges XENV_FPA IN_CB.
Proof. exists 0x6043d4, 0x6043d5. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB; lia]. Qed.

Lemma XENV_locA : fp_local XENV_FPA XENVA.
Proof.
  intros m m' X AG. apply (XENVA_resume m m' X).
  - intros a (Ha & _). exact (AG a Ha).
  - apply (rw_cells_agree_nw bsegs m m' _ _ (XENVA_incb m X)). intros a Ha. cbn [cells_size csize Nat.add] in Ha. apply AG.
    exists 0x6043d4, 0x6043d5. split; [unfold XENV_FPA; apply in_or_app; left; cbn; tauto| unfold IN_CB in Ha; lia].
Qed.

Lemma XENV_imgA : forall x, in_ranges XENV_FPA x -> client_static x /\ ~ drv_cell x /\ outside IO_FPA x /\ outside LIB_FP x.
Proof.
  intros x (lo & hi & Hin & Hx). cbn in Hin.
  split; [| split; [| split]].
  - apply client_static_intro.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
  - unfold drv_cell, ERRNO_A, TP_A, SSP_GUARD, TR_INIT, g_read_stage.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; lia|]). destruct Hin.
  - unfold IO_FPA. cbn.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; (split; [lia| split; [lia| split; [lia| exact I]]])|]). destruct Hin.
  - unfold LIB_FP. cbn.
    repeat (destruct Hin as [E|Hin]; [injection E as <- <-; (repeat (split; [lia|])); try exact I|]). destruct Hin.
Qed.

Definition xit_rt (m : mem) : Prop :=
  ro_cells bsegs m 0xc82d0 [C8 (Z_to_bv 64 0x87904); C8 (Z_to_bv 64 0x35b30)]
  /\ ro_cells bsegs m 0xc9730 [C8 (Z_to_bv 64 0xc82e0); C8 (Z_to_bv 64 0xc82d0)]
  /\ ro_cells bsegs m 0xc8a40 [C8 (Z_to_bv 64 0xb8158); C8 (Z_to_bv 64 0)]
  /\ (exists d : word, ro_cells bsegs m 0xca770 [C8 d])
  /\ ro_cells bsegs m 0xc96f0 [C8 (Z_to_bv 64 0xcd330); C8 (Z_to_bv 64 0xce6b0)]
  /\ ro_cells bsegs m 0xc8a50 [C8 (Z_to_bv 64 0x161820)]
  /\ ro_cells bsegs m 0xc8a60 [C8 (Z_to_bv 64 0x1638a8); C8 (Z_to_bv 64 0xcf578); C8 (Z_to_bv 64 0xd1d78);
                               C8 (Z_to_bv 64 0xd2a68); C8 (Z_to_bv 64 0xd2a70); C8 (Z_to_bv 64 0xd2a60);
                               C8 (Z_to_bv 64 0xca8e8)]
  /\ ro_cells bsegs m 0xcf590 [C4 (Z_to_bv 64 1)]
  /\ rw_cells bsegs m 0xcf630 [C8 (Z_to_bv 64 0)]
  /\ ro_cells bsegs m 0xd1d78 [C8 (Z_to_bv 64 0x7fff8000)]
  /\ rw_cells bsegs m 0xd2a58 [C1 (Z_to_bv 8 1)]
  /\ ro_cells bsegs m 0xd15dc [C1 (Z_to_bv 8 1)]
  /\ ro_cells bsegs m 0x163920 [C8 (Z_to_bv 64 0xffffffffffffffff)]
  /\ ro_cells bsegs m 0xca8e8 [C8 (Z_to_bv 64 0xc1f0c)]
  /\ ro_cells bsegs m 0x163c20 [C1 (Z_to_bv 8 0)]
  /\ stk bsegs m XS1_LO XS1_HI /\ stk bsegs m XS2_LO XS2_HI /\ stk bsegs m XS3_LO XS3_HI.
