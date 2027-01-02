(*              (Part D,           ): deflateInit2_ LAYER D. The state deflateInit2_ hands to deflateReset, as
   ZdInitRstU.srep_atI0 of a memory twin. The model runs under the statement's allocation oracle G0; the hooks give each
   grant's bytes only as `exists body`. The twin is the same construction (DeflInitLib.sIF) with every oracle the
   grant's own bytes ([bor body]), and its pending_out chosen so that pending_buf + pending_out is the grant's junk at
   offset 32 (deflateInit2_ never stores pending_out; deflateResetKeep overwrites it, so the twin after the reset is
   DeflInitLib.sLM over the same oracles, and DEQs with the G0 state is ZdDeqInitU.sLM_deqs).
   - [vals_I]: the 59 scalar values of the twin (_tr_init's six descriptor fields at the grant's bytes).
   - [init_scalarsI]: the scalars, from ZdInitRawU.di_ok: a stored field is its cell ([st_C8] / [st_C4] / [st_C1]),
     every other field is read inside one of di_ok's grant pieces ([jk_u8] .. [jk_u64]).
   - [init_arrays]: the inline arrays (trees, bl_count, heap, depth): grant pieces at 204 and 3008.
   - [blk_bytes_cells] / [blk_ush_cells]: window / prev / head / pending_buf from their grants' bytes.
   - [init_zsrep]: the z_stream new_stream left, as zsrep of zstrm0. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel Deflate DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Malloc Require Import MallocBlocks.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require Import DUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Tr2.Sp Require Import ZRepU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU Require AddrU.   (* the build's address table: qualified names only, never Import *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require DSLayout MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6U Require Segs6u DS6u TrApi6u.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require Import ZdRepU ZdFrameU ZdInitCellU ZdInitRstU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitRawU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdInitRepU () := KReplay.lz_vm "#$<7I45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list!sd@N00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState5cstrm00C9!t+Z3Lib4Step8rw_cellsC!tw[4D17b2DU5DUImg5psegsC;!ssb2Zd;ZdInitRawU45di_ok!wP25Logic2eq!wj>3nat00C!xq<length!sF23Nat;of_num_uintK!sE16!xU%4uint01!sC27Decimal!sD%7!sD@;!sD@8!sD@:!sD@1C56Stdlib6ZArith6BinInt1Z2le!}/>Z!s`>3add!sa@!}EH!t->powC!|<k6ZIface8init_u64!zOnCellU3borK!zM9x01!#39<prod!}m^2E16MemRel6field!}lb3D6U6Segs6u8s6u_!}q$!tj^8DSLayout:dsl_l!s1$!tpe7TrApi6u7dvals6uC!#6Qw:set_gzhead!yCg:!#4l%epU5twinIK!vvg7ds_ptrs!#3}3!yy31C!z[78eq_ind_r!uXr6vals_I!{w83and01!{Xf4cell!um<3nat!#40-!sE71I!to<0!#4E<mul!sC<6shift!sF=3sub!#5&r5wrap8!s|s:Z_DEFLATED!t%s7swrap32!#8'y32!wE=div!uDy64!uDz16!zc84True00!#4Hrst_C8!#:f9q01I!#E5^5Cells!}l$!#Ic-!}O2!#HS&1K!t:k1C!#KB?7Z_to_bv!#=:;:comparison!u->!sL/1!sLH3!#7976!#79$!xc85False!tS4!y$/!#8689!s_$_ind!#4h<modulo!ygw4!x9l2!vwH2!#:lrjk_u6!u<m5!#ESr2sl!yF3Peano2le!#LZ33Nat3add!#Ei<bool!#;F,5!y>$8!sw$Na!sf%lebK!sfA1!sf?6leb_le!zJ=of_natC4!sF&9micromega;ZifyClasses7rew_iff!sMB5mkrel!{}87iff_sym!tW34Znat5Nat2Z7inj!t3$!sI=9is_nonneg!uG<>pow_po!sND2lt!sB<:pow!sf&!wB=list01I!v05:ZM!v;,!t#$!z6$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eK!#5i4!ul-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#5N<!ur%1!#<=C2!v{<8B!uI&C!yL@CZ!sT$Checker_sound!sXA=!sX0C!y`<4find!uzE!vEF7C3!#>$$7tactics<f_equal_help!{P@3!sD@!x8J!y&F4!}rB2K!vr@!}r02!tdD5Psatz06!sOK4!u7>3Pol!z#/!#[753!t6K!u\O1!#?yv!#E4l4!#?Sv3!#@Qr;!#N1%_mod!t%x64_mod!{C2!#bb0!#Buw16!s|r9!#Wa$_eq!#WIe5!#jh`!#Q$:arr_get!#^6x?ds_dyn_ltree_fc!t4~!t4+dl!t4~yn_d!uB~!uB,d!uB~te=ds_bl_!u@~!t21!u>{;!t2%coun!{$z7ds_heap!t+y8ds_depth!#4#q8jg_arr!#5#t!s~%s!#9Js7!t#%!#bX\!#l?'4DS6u;ds6u_array!#x}r15zs_stC!#>2d8cells_a!sra3Mem5wr!smc!ta%:!ta%sizeC<!vUb3Tr22Sp5ZRepU5zsrep!#:[r6zstrm0!s}s;zs_total_in!t&s<!t&+!#tm^!t'>data_type!#gjszs_adler!$%`9x00!yJsmsgU!yJv_ms!#Y,<3opp!#74rcell_rw8!s~g8ZdFrameU9!~S$_sub!#Rm59SatDivModCZ_mod!#[3%!#[z&!#Gcrg!$%=j!vT/zeros112K!$7UC!#k\AD!#k\%_obligation_1!#6+e7!xF$at!#U#H5!ylz4!x<w32!#V}D6".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).

(* ===================================================================== *)
(** ** the twin *)

Definition twinI (body bW bP bH bB : list byte) (b0 bw bp bh bb : N) (cs : cstrm) (wr wb9 ml lv st0 B : Z)
    : deflate_state :=
  set_pending_out (sIF (bor body) (bor bW) (bor bP) (bor bH) (bor bB) b0 bw bp bh bb cs wr wb9 ml lv st0 Z_DEFLATED)
    (init_u64 (bor body) 32 0 - B).

(** its scalars, in DSLayout's order (the six descriptor fields at the grant's bytes) *)
Definition vals_I (body : list byte) (pv wr wb9 ml lv st0 W P H B : Z) : list Z :=
  [pv; 42; B; Z.shiftl 1 (ml + 6) * 4; B + (init_u64 (bor body) 32 0 - B); init_u64 (bor body) 40 0;
   wr; 0; init_u64 (bor body) 64 0; wrap8 Z_DEFLATED; swrap32 (init_u32 (bor body) 76 0);
   Z.shiftl 1 wb9; wb9; Z.shiftl 1 wb9 - 1; W; init_u64 (bor body) 104 0; P; H; init_u32 (bor body) 128 0;
   Z.shiftl 1 (ml + 7); ml + 7; Z.shiftl 1 (ml + 7) - 1; (ml + 7 + 3 - 1) / 3;
   swrap64 (init_u64 (bor body) 152 0); init_u32 (bor body) 160 0; init_u32 (bor body) 164 0;
   swrap32 (init_u32 (bor body) 168 0); init_u32 (bor body) 172 0; init_u32 (bor body) 176 0;
   init_u32 (bor body) 180 0; init_u32 (bor body) 184 0; init_u32 (bor body) 188 0; init_u32 (bor body) 192 0;
   lv; st0; init_u32 (bor body) 204 0; swrap32 (init_u32 (bor body) 208 0);
   init_u64 (bor body) 2904 0; swrap32 (init_u32 (bor body) 2912 0); init_u64 (bor body) 2920 0;
   init_u64 (bor body) 2928 0; swrap32 (init_u32 (bor body) 2936 0); init_u64 (bor body) 2944 0;
   init_u64 (bor body) 2952 0; swrap32 (init_u32 (bor body) 2960 0); init_u64 (bor body) 2968 0;
   swrap32 (init_u32 (bor body) 5300 0); swrap32 (init_u32 (bor body) 5304 0);
   B + Z.shiftl 1 (ml + 6); Z.shiftl 1 (ml + 6); init_u32 (bor body) 5900 0; (Z.shiftl 1 (ml + 6) - 1) * 3;
   init_u64 (bor body) 5912 0; init_u64 (bor body) 5920 0; init_u32 (bor body) 5928 0; init_u32 (bor body) 5932 0;
   init_u16 (bor body) 5936 0; swrap32 (init_u32 (bor body) 5940 0); 0;
   init_u32 (bor body) 5960 0].   (* zlib 1.4: the 60th scalar, slid at 5960 (read in the grant piece at 5960) *)

Lemma vals_I_eq : forall body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B S,
  TrApi6u.dvals6u (set_gzhead (twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B) 0) (DSLayout.DSP pv W P H B) S
    (init_u64 (bor body) 2904 0, init_u64 (bor body) 2920 0, init_u64 (bor body) 2928 0,
     init_u64 (bor body) 2944 0, init_u64 (bor body) 2952 0, init_u64 (bor body) 2968 0)
  = vals_I body pv wr wb9 ml lv st0 W P H B.
Proof. intros. reflexivity. Qed.

(* ===================================================================== *)
(** ** cells of a cell list *)

Lemma swrap32_mod : forall x, x mod 2^32 = swrap32 x mod 2^32.
Proof.
  intros x. unfold swrap32, two31. rewrite wrap32_mod.
  rewrite Zminus_mod_idemp_l. f_equal. lia.
Qed.

Lemma swrap64_mod : forall x, x mod 2^64 = swrap64 x mod 2^64.
Proof.
  intros x. unfold swrap64, two63. rewrite wrap64_mod.
  rewrite Zminus_mod_idemp_l. f_equal. lia.
Qed.

(** a stored cell, as an E1 cell of any value equal to it modulo the width *)
Lemma st_C8 : forall (m : mem) S cs o x v, rw_cells psegs m S cs -> cell_at cs (Z.to_nat o) = Some (C8 (Z_to_bv 64 x)) ->
  0 <= o -> x mod 2^64 = v mod 2^64 -> MemRel.cell psegs m (S + o) 8 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegs m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_mod m (S + o) 8 x); [|change (8 * Z.of_nat 8) with 64; exact E].
  apply CellBridge.cell_ov. rewrite <- CellBridge.le8_Z_to_bv. exact R.
Qed.

Lemma st_C4 : forall (m : mem) S cs o x v, rw_cells psegs m S cs -> cell_at cs (Z.to_nat o) = Some (C4 (Z_to_bv 64 x)) ->
  0 <= o -> x mod 2^32 = v mod 2^32 -> MemRel.cell psegs m (S + o) 4 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegs m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_mod m (S + o) 4 x); [|change (8 * Z.of_nat 4) with 32; exact E].
  apply CellBridge.cell_ov. rewrite <- CellBridge.le4_Z_to_bv. exact R.
Qed.

Lemma st_C1 : forall (m : mem) S cs o x v, rw_cells psegs m S cs -> cell_at cs (Z.to_nat o) = Some (C1 (Z_to_bv 8 x)) ->
  0 <= o -> x mod 256 = v mod 256 -> MemRel.cell psegs m (S + o) 1 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegs m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_mod m (S + o) 1 x); [|change (2 ^ (8 * Z.of_nat 1)) with 256; exact E].
  apply CellBridge.cell_ov. exact R.
Qed.

(** a field read inside a grant piece [CB n (sl b o n)] of a cell list *)
Lemma jg_u64 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 8 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u64 (bor b) f 0 mod 2^64 = v mod 2^64 -> MemRel.cell psegs m (S + f) 8 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_mod m (S + f) 8 (init_u64 (bor b) f 0)); [|change (8 * Z.of_nat 8) with 64; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  apply (piece_u64 m S cs o n b (Z.to_nat f) H C L); lia.
Qed.

Lemma jg_u32 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 4 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u32 (bor b) f 0 mod 2^32 = v mod 2^32 -> MemRel.cell psegs m (S + f) 4 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_mod m (S + f) 4 (init_u32 (bor b) f 0)); [|change (8 * Z.of_nat 4) with 32; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  apply (piece_u32 m S cs o n b (Z.to_nat f) H C L); lia.
Qed.

Lemma jg_u16 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 2 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u16 (bor b) f 0 mod 2^16 = v mod 2^16 -> MemRel.cell psegs m (S + f) 2 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_mod m (S + f) 2 (init_u16 (bor b) f 0)); [|change (8 * Z.of_nat 2) with 16; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  apply (piece_u16 m S cs o n b (Z.to_nat f) H C L); lia.
Qed.

Lemma jg_u8 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 1 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u8 (bor b) f 0 mod 2^8 = v mod 2^8 -> MemRel.cell psegs m (S + f) 1 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_mod m (S + f) 1 (init_u8 (bor b) f 0)); [|change (8 * Z.of_nat 1) with 8; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  apply (piece_u8 m S cs o n b (Z.to_nat f) H C L); lia.
Qed.

(** the same inside the struct: closed piece bounds, the struct's own range *)
Lemma jk_u64 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 8 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u64 (bor b) f 0 mod 2^64 = v mod 2^64 -> MemRel.cell psegs m (S + f) 8 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u64; eauto. lia. Qed.

Lemma jk_u32 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 4 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u32 (bor b) f 0 mod 2^32 = v mod 2^32 -> MemRel.cell psegs m (S + f) 4 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u32; eauto. lia. Qed.

Lemma jk_u16 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 2 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u16 (bor b) f 0 mod 2^16 = v mod 2^16 -> MemRel.cell psegs m (S + f) 2 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u16; eauto. lia. Qed.

Lemma jk_u8 : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 1 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u8 (bor b) f 0 mod 2^8 = v mod 2^8 -> MemRel.cell psegs m (S + f) 1 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u8; eauto. lia. Qed.

(** closed numeric side goals (nat literals of 5000 or more are Nat.of_num_uint terms: no lia) *)
Ltac zc := first [ (vm_compute; congruence) | lia ].
(* zlib 1.4 (                 ): `f_equal; assumption` closes the gzhead field's read inside the block (the 8 bytes
   at 56 are not stored at 1.4; init_scalarsI takes their value 0 as a premise) *)
Ltac modeq := first [ reflexivity | (f_equal; lia) | (f_equal; f_equal; lia) | apply swrap32_mod | apply swrap64_mod
                    | (f_equal; assumption) | (vm_compute; reflexivity) ].
Ltac lenb HL := rewrite HL; apply Nat.leb_le; reflexivity.

(*             speed: the body from HL, and the piece's cell_at reflexivity LAST, so a wrong piece fails at the cheap
   bound checks (zc) instead of after computing its slice (g11: fields in the late pieces 2.2-3.6 s u each) *)
Ltac jp HC HL o n :=
  let bd := lazymatch type of HL with length ?bd = _ => bd end in
  first
    [ eapply (jk_u64 _ _ _ o n bd); [exact HC | | lenb HL | zc | zc | zc | lia | lia | modeq]; reflexivity
    | eapply (jk_u32 _ _ _ o n bd); [exact HC | | lenb HL | zc | zc | zc | lia | lia | modeq]; reflexivity
    | eapply (jk_u16 _ _ _ o n bd); [exact HC | | lenb HL | zc | zc | zc | lia | lia | modeq]; reflexivity
    | eapply (jk_u8 _ _ _ o n bd); [exact HC | | lenb HL | zc | zc | zc | lia | lia | modeq]; reflexivity ].

(** one field of the struct deflateInit2_ hands over: a stored cell of di_ok, or a read inside one of its grant pieces *)
Ltac fld HC HL :=
  first
    [ eapply st_C8; [exact HC | reflexivity | zc | modeq]
    | eapply st_C4; [exact HC | reflexivity | zc | modeq]
    | eapply st_C1; [exact HC | reflexivity | zc | modeq]
    | jp HC HL 32%nat 16%nat | jp HC HL 56%nat 8%nat | jp HC HL 64%nat 8%nat | jp HC HL 73%nat 7%nat
    | jp HC HL 104%nat 8%nat
    | jp HC HL 128%nat 4%nat | jp HC HL 148%nat 48%nat | jp HC HL 204%nat 2804%nat | jp HC HL 3008%nat 2880%nat
    | jp HC HL 5900%nat 4%nat | jp HC HL 5908%nat 44%nat | jp HC HL 5960%nat 8%nat ].
(* zlib 1.4 (                 ): the piece list follows ZdInitRawU1.di_x's 1.4 cut: the gzhead piece at 56 (not
   stored at 1.4) and 44 bytes at 5908 (bi_used at 5944 is inside them; high_water is at 5952) *)

(* ===================================================================== *)
(** ** the scalars *)

Lemma init_scalarsI : forall (m : mem) S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B,
  rw_cells psegs m S (ZdInitRawU.di_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  0 <= S -> S + 5968 <= 2^64 ->
  init_u64 (bor body) 56 0 = 0 ->   (* zlib 1.4 (STATEMENT CHANGE): gzhead is not stored; the zeroed block has 0 there *)
  ds6u_scalarsI m S (DSLayout.DSP pv W P H B) (set_gzhead (twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B) 0).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitRepU ()) [] "#'T:p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;S1:Q10Q11Q!sM%;O1S1<O1pB1000g002]S1=g003;S1>Q1<O1S1?Q!s%-g003[S1@Q!s%-g0049Q1=!s%>g005Wg006bS1AfFfEg007oS1BfDf4f9f8f7f6f5f3f2f1f0O;O4g009ES1Cg009_S1Dg00:>S1EQ1<fEO2g00:^S1Fg00;=S1Gg00;ZS1Hg00<8S1Ig00<VS1Jg00=4S1Kg00=RS1LO1!s$,S1MO3g00>0S1Ng00>LS1OfGO2Q!s5%jS1PfHg00?GS1Q!w>2?eS1R!s4$!s++R!s2'!wV&SO1S1TO1S1UO1S1V!s<%W!tQ1X!uB$@JS1YQ!t3&!se&Z!s6$!x/$[O2S1\O2Q1C!vl%@gS1]g00B@S1^fHO1Q!to0!tX%!sn&_!t9'`O1S1aQ1OO3!s'$g00CTg00CnS1bQ!s%0=Q1=O2S1c!s-&d!s-&e!s-&f!s-&gQ1gg00DNS1hg00EXS1ifLfKg00FjS1jg00H:S1kg00ILS1lg00JmS1mfJfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f6OAQ1O!v:$LBS1nf:!y='O5fKf0O4O5i201dpB0120g00MQS1oQ!th$Q1oQ!ty$!s/$d!s/'c!s/'!zT%]Q1^fI!vY9!xE+!x,$pO1S1qO1S1r!x'1s!vf$S1t!st>!s+%!sd$uO1S1v!sg/w!sg&xO4!si;!sf%!sa$y!sa/z!sa&{!sa@!s%%VO1S1|O1S1}O1S1~!sj&20O1S21!so%22!so=RQ!s_$23!s_'4O1S25!s_&6!s_@RQ!tH$27!s`%8!s,%9O1S2:!sg&;O4S2<g00N1S2=Q1>Q1=O1g00NOfIf9!y'+:!#3/&O;S2>!sN'Q1hQ!z4%Q1jf0O5i211l!y-$1g00OeS2?g00P@S2@Q1AfKQ1PfJ!yt'QHS2AQ!s%7g00QgS2B!u#%C!s,%D!ux'EO1S2Ff9O5g00RFS2GQ!t,1Q!#6c$2HO2Q2D!v5'!y#%SO1S2IO1S2JO1S2KO1S2LO5S2MQ!sn76O1S2NO2Q2Ff5O5S2O!sM8!w</!~Z%2PO1S2QO1S2RO1S2S!sj$g00RaS2Tg00S>S2U!sc$3O1Q1Pf<Q1QQ2PO1O2O2S2V!sB$!x\$WO2S2XO5S2Y!tL87O1S2Z!t/$Q1Pf5g00S^S2[!y1-2Z!x_&\f5!t-%]O5S2^!uD=!vC%_O1S2`O1S2a!t-&!sy,!#4~$S2bO5S2c!sp:!ut%dO1S2e!wU$f>O5S2f!sU5!t/'OO5S2g!sF5[!tO31[!tO&hO5S2i!w_D!vj$j!y\'kO1S2lO2!z0$B!{Z$T;S2mg00UQS2nO1O5S2o!s|>RQ!st,pO1S2q!uW$g00VlS2rg00XDS2s!vN+q!t}&tO1S2uO5S2v!vS;!w8$wO1S2x!{&%!yA,f=O2S2yO5S2z!se;!{<${O1S2|!w:%=O5S2}!uB>p!u=%~O1S30!tA&[Q2y!tD'O2S31O5S32!tB;dO1S33O1S34!|=%8O5S35!w\C!{W$!vc%36O1S37!xU337!vV%3!sw$9!sw;`!sj%:!tK%7O5S3;!y%D!#=7%!sa%<!sa%6O5S3=!sa;8O1S3>O1S3?!vE&!xO+3?!tw&@O5S3A!yP@16!tF,B!xQ3Q!~l'1_O1S3CO2S3DO2S3EO5S3F!uLD5O1S3G!t/,!#5^%3DO5S3I!tf@!s]/J!xv+3E!xv/KO5S3L!xv;k!sc%M!{r'Y]S3NQ2[Q1PQ3!#73$!#5{'3OO2!t$/PQ3OO2S3QO5S3R!t0;!zj%3!#6P'Z:!yD/S!wK&TO1S3UO5S3V!so;w!so%W!x74W!sj&XO5S3Y!~aA!yY$S3Z!s,%[!sr4!#4S%3\O5S3]!tY;{!se%^!se&r!sh/^!sh&!x{$`O5S3a!taAJ!x2,b!t^4b!st&cO5S3d!t^;~!se%e!se4e!se&fO5S3g!tV;r!se%h!se4h!se&iO5S3j!se8}O1S3k!s`4k!s`&lO5S3m!|kAU!uw,n!so4n!so&oO5S3p!so:3!z_&q!se4!#7l%3rO5S3s!wOAR!tV,t!so$f;O5S3u!}xC2QO1S3!#F,'S3w!sd%:O5S3x!}wA!s\-y!u34y!u3&zO5S3{!ur;6!se%|!zK7|!sh&!wl$~O5S40!sm5s!}Q$Q1tO5S41!udA2Q!#Hf/42!tD642!tD%43O1S44O5S4!#9O5w!tD&xO5S46!sF5z!sF&{O5S47!wJC!#Ii/48!td78!td&9O1S4:O5S4!#9h421!tD%22O5S4<!sF55!sF&6O5S4=!vJC27O1S4>!te'?O1S4@!tj7@!tj&AO1S4BO5S4C!tJ5!#;s$Q2;O5S4D!|bA!s+%RQ!#5@%4E!v=/F!tQ7F!tQ&GO1S4HO5S4I!w;C!s|1J!s|7J!s|&KO1S4LO5S4!#I082Q20!sm%!#I5$Q1Pf5Q2VO2S4OO5S4P!xpD~O1S4Q!t^,R!t^&VO5S4S!vM@!s]/T!}=34T!u:&UO5S4!#:=;4!se%!#:=&TQ2[Q!#J5%3O1O2!#;s$4XO5S4Y!uCC!#PO&!sz%!#JK&!#;}'4!#J>%4[O5S4\!st:4?!se%]!se4]!se&^O5S4_!xUD>O1S4`!t^,a!vA4!#J{%4bO5S4c!w2A!so-d!so4d!so&eO5S4f!w2;9!se%gO2Q2Cg00[R!sg+g!sg&hO5S4!#K+>RQ!#Si$!sq%j!z{7j!sr&kO1S4lO5S4m!~PC12Q1WO1S4n!x//oO!#MC+4p!w6D!sb0!#:r34!#:r%4rO5S4sg00\kS4tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4zO2S4{O2S4|O2S4}O2S4~O2S50O2S51O2S52O2S53O2S54O2S55O2S56O2S57O2S58O2S59O2S5:O2S5;O2S5<O2S5=O2S5>O2S5?O2S5@O2S5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[O2S5\O2S5]O2S5^O2S5_O2g00]GS5`fKfJQ1B!#Y&;5aQ1Of9f9f4g00^\S5bQ1:g00_6S5cO1g00`@S5dQ5cg00`bS5eg00alS5fQ19f9O2!#Un$Q1Cg00bRS5gg00c8S5hg00c^S5iO3S5jf0Q5jg00dDS5kQ5gQ5h!s+$gp-0f0Q4tg00d`S5lQ5li221cn0112200030!s#$i231epB0123g00e=S5mQ5if0O6Q5lg00eYQ5lf!xS$ni242H0pB2124i253Heq!s3$5i261x!sk$6S5oQ1NQ1OQ1OO2dQ5b!#du$f8S5pf9Q1\O2O2O:Q2?Q2MQ5_g00fXS5q!vp$5aQ2HQ2LQ2Lf4!sb$:Q5cO1Q!vH'gmS5rQ!vC$Q2L!vD-Q!v?$i7S5sQ!v:%tf0Q5tQ!v5&s!v5/5lQ4tQ5l!v'3!u~%Q!uy/Q5n!ug%!u`%!u['u!u[&2H!u[+Q5pQ2LQ1YQ1ZQ2!y[$v!ub-OQ5^Q!yO&5aQ2Nf5f5!u[6Q5e!uV%f5!uU+!t=,N!t=/f5!vm1YQ5]!t1/SQ2XQ2X!t3?Q2X!t46S!uK1X!t51^Q5\g00i]S5w!t:+A!s%jF!#4h+!#4n%5x!s93!sI5yQ5xfIQ2ZQ2]!yO9k3S5zQ5xg00l=S5{fIQ!s\$O3!uP$2S5|Q2=Q1DQ1MQ1Dg00mPS5}g00mjS5~!sS&2S60f0O2i271n!xz$7!sY$DQ2G!}a%nAS61g00naS6!#pp$2g00oAS63O3Q5}f2f1O2!#re$S64Q5}!sK%Q1CQ61Q62!sG%Q63O3S65!sO%Q65Q5}f3f2!sa'g00oa!s`%f1n2001!{$%120!~6'81m!tp$8!tv%S66!ty&64pB1!s>$1!s>$7f0Q60Q1MQ5b!tR$3O2S68O3!{_%Q!#rh$IO2S69f3O6S6:Q!~D$g010DS6;Q5yO1S6<!{\$d!y^'P!wU$HO2Q1PQ6<Q6;Q!x9$2S6=!sM,6=Q1XO2dS6>g010dQ1C!tr$9Q1MO3!#q<$Q6;Q69O1S6?Q6;Q1MO1S6@O3S6Ag011K!uN$=!s`%O1!sI$C!#h~%D!x:$120!sp+f1!sI$f0O1!t-&D!vf$3g012M!vq%O3i291y!vW$9!~Q%Q69Q6?!{{&6?O2Q1MQ6@!s7'@O2O<f3O4S6BQ!te$30S6C!tz&D!|g&6@O2S6EQ6C!vs&KO2S6FO1S6G!sI';Q6F!vD%Hg013UQ1ZQ1[O2S6Ig014=S6JQ1OQ1ZO2!#6g&[O2Q!s<&\!y7'!yx'K!sK'ZO2S6LQ4tg014Y!s|%f1O3pB!yE%:2Ha!ua$:S6MQ!sP$!sa'!s{/!sF$NQ1=g015=S6Og015]S6PO1Q1>Q6PO1g016IS6QQ1=f!u?$Rg016gS6S!#n'%17ES6Tg017iS6U!s;'8TS6Vg0193S6WQ6Wg019SS6Xg01:3S6YQ!sQ&Q6VQ!sG$Q!sB%WS6Z!t^%;BS6[!xx$OO2S6\g01;eS6]g01<LS6^!sA$!{C$_O4g01<oS6`O7S6ag01=OS6bQ6WO1Q6aO8g01>1!tA,XO2S6cg01>Sf0f2Q68!}g%g01?Ef0f2!}i&dg01@1!tR%f1O!y#$di2;4__ff!|^$;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!wT$>!sr$NQ1O!#3+$!s0$1!wW0>f0fPf8O2i2?7__arith!sp$?i2@7__sat57!s7$@i2A!s7&8!s7$Ai2B5cstr!#=l$Bi2C4cstr!s4$Ci2D3HL!sA%DS6eQ!{B$Q6DQ6EQ6GQ6HQ6IQ6KQ6MQ!y&$Q6OQ!xx/Q6RQ!xd&Q6T!x/7Q!xF9Q!xA'@PS6f!t$$_Q!xJ&XO2O3Q!xD$A3!sA$!s>%!{w$9O3O4Q!xD%gQ!x?+gO8Q6cQ6d!wI%!w=%!w4%!w+1Pf0!t0$!{[$!s8&1!s8,!w<47O2!w1%!v~%!vs%!vj%!vb%!v['hg01AVS6i!t8$!#<F$\O1!s-$]O1Q1\Q1\Q!sE+1=!#8H%5p!sQ%Q2]!#3r%!sD-!~C'jQ5pO2S6k!whE!wk5g01B!vf%!}h$2O2f!s:$Q!w\$O4!x0,!wq>Q6_g01BoS6lQ!ww&!|}%!$&C%2S6mg01CVS6n!sU%Q6mO3!wt+!wdAi2E4__x2!s4$E!u{'CQ1=f0!wh%2[f0f1O2O2O3!we%!s+$Ef0f;!#Qn%O!#um+!w{IO8!w8'\O2S6oO8OAQ2?Q2cQ5[Q!#A2+!#?d'aQ2bf4Q5|Q6:!#:}&<Q2aO2d!#;w$Q1P!sL$HO2Q!#;K$6>Q6eQ6h!#BL,b!#BL&!t;%fQ5ZQ!#GE,ef>f>!#CY7!#G>%f>!#CX5e!#Df/>Q!#Eq/gQ5YQ!#CRt5y!#C7;6p!s1,q!sD5rQ2FfIQ1aQ1O!ua8zQ2FQ5{fIQ!sR$!#CK&!#CH-Q5}Q5~!sF&2S6sf0O!yW%7Q66Q!#A+$sQ1MQ!#@y,!#@o$!ws&6;Q6rO1S6tQ1!x211a!#@g+tQ6;Q2FO1S6uO2S6v!#@j,v!#@j$!xQ&!~Z/!#zt,!#XH%6w!~l%1O!~lD6wQ1OQ!~LFg01D9S6xQ6Pg01DYg01EE!s>%En!s-%FW!s-%G8S6y!}b&g01GVS6zQ1=!x9$B!ye$3Q!s8&BO2O3g01H?O2!#3S&O3!#8Bi!~x$lQ6\!#7m'{!#7m+{!#7mG!~v'O!#Dn&f!$0F$!#7c0!~t-!wI&f6!~vL!~k-iQ5X!|KF6r!{M5|!{M&[Q2h!{MC|!{MB|!{M&}!{M7}!{MC|O1S6~Q1[!{M1[!{M,~Q!{E$70!{E,70!{E0!#4p+h!#4p0oQ5Wg01Hk!vB+lQ2HQ2mQ2nO1!#Nm71J@Q5fQ1;!tO$!#4|3l!#QV0!so%!#^C%3!#jK$!#54+vQ5Vg01KJS71!#59E6|!wo3O1S72Q2EfIQ2qQ2u!wq;E!wq%!sR$!wq>!sF%2S73!wq673!wq:!#3W$;Q72O1S74Q2q!#9L0qQ2W!wq%74Q6;Q2EO1O2S75!wv-5!wv/g01L`S76Q2tO1!wp&zQ5U!#9b-xQ2yQ2y!#9d>Q2y!wg6x!wg1y!#9f0}Q5T!t5/|f=f=!#:q?=!t26|!#:q/=!t1032Q5S!t1-30!vC$yQ!#5:'S77Q31!uP@77!tD530!uP031!tE15Q5R!#Yx,34f8f8!#['?8!t264!uP08!#Yt/39Q5Q!#=Cu!s%872!{r5!s$OS78!#59$37Q38!#59A!sR$!|F?!sF$2S79!|F79!#59A78O1S7:Q37!|F037!#59'7:!#59%;!|A-;!#59838!#59/3;Q5P!xf/:f7f7!xf@!yr7:!xf07!xf1=Q5O!t1/<f6f6!t1@6!t16<!t106!t11AQ5NQ!#5{G!s%P78!y@E!s$1S7<Q2DfIQ3?Q3@!yN;D!yN&<Q2D!yN?!sF$2S7=!yN7=!yNC<O1S7>Q3?!yN1?!#6n+>Q6;Q2DO1S7?O2S7@!yV-@!yV:@!#3>&!yV%FQ5M!#4]-BQ3EQ3E!#4M?3E!xN6B!#4M0E!#4M0IQ5L!t5/HQ3DQ3D!t5AD!t56!#il03D!t51LQ5K!t5/J!vP$E!#6{-AQ3K!#6{@A!tE6J!tE1K!tE1RQ5J!tE/MQ3NQ!$GO'jO1S7BO2S7C!#|7$7DQ3Q!tRA!uq7M!x=$!#IA,7D!#I/$3QO1Q5vQ5v!#I/;!tA$Q6k!sG,3NQ7CO1Q3NQ3PO1Q3OQ3O!sf63N!sQ%Q3PQ5bQ6jQ3NO2!#Z/`!#HT?!#Yk07B!#Iw$lQ!#Tm%f!sK63C!sK%!s3%O!s3-!$$Q'!#UFIQ!#I=&!#Z/$7BO2!$>P%!s6$3C!$%C%!t#/!#Z3'BO1!#I<I!y`%!tx$8!s5+!yi$8!yi&VQ5I!#<[i7<!#5ND!s$%S7EQ6qfIQ3SQ3U!#5T96q!#5T%EQ6q!#o''7F!#5W6!sI$2S7G!#5W6G!#5W7S7H!#EJ,EO1S7IQ3S!#50+1PQ3S!#<&+IQ6;Q6q!~;%J!#5W,J!#lM%7K!#EM'N;Q3T!#EJ&3YQ5H!#9k,!ur+WQ3Xf4Q7FQ!tY+7IQ3W!tQ1W!#7,$!tA%!t2'!#3%,X!#6f0]Q5G!t;7[Q3\!t;6[!t;1[!t;B\!t;1aQ5F!t;7^Q3`!t;6^!t;1^!t;876Q3_!vZ+dQ5E!t07bQ3c!t06b!t01b!uEBc!uE1gQ5D!t;7eQ3f!t;6e!t;1e!t;Bf!t;1jQ5C!t;7hQ3i!t;6h!t;1h!t;Bi!t;1mQ5B!t;7kQ3l!t;6k!t;1k!t;Bl!t;1pQ5A!t;7nQ3o!t;6n!t;1n!t;Bo!t;1sQ5@!t;7qQ3r!t;6!#Pb03q!t;Br!t;1uQ5?!#<n-tf;f;!#O=?;!#<N5tO!#=z,f;!#=y0xQ5>!t1/wf:f:!t1@:!t16w!t10:!t11{Q5=!#G'u!s%~!s%$7E!#9OD!s$qS7LQ!twV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%L7L!$$-D!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$IS7MfIQ3yQ3z!$v097M!$v0%LQ7M!$v0+N!$v06!sI$2S7O!$v06O!$v09P!%+d,LO1S7QQ3y!$l,0y!%+d+Q!sN$M!$v0$R!sM,7R!$v0&S!$k73z!$k7/40Q5<!$lL-LQ!u{%|Q3~f4Q7NQ7P!s|'QQ3|!tZ1|!$lL%!tJ$!t;+76Q3}!$sg&41Q5;!${F,!t0'1sQ1t!t051s!t001s!$xn$!t02!uE+1t!%5[/45Q5:!uE642Q44!t;542!t;042!uE;43!uE+6Q59!uE7wQ1x!uE6w!uE1w!uEBx!uE17Q58!t;7zQ1{!t;6z!t;1z!t;B{!t;1;Q57!vZ78Q4:!vZ68!vZ18!vZ<9!vZ+<Q56!uE621Q22!t0521!t0021!uEA22!uE1=Q55!t;75Q26!t;65!t;15!t;B6!t;1CQ54!vZ7@Q4B!vZ6@!vZ1@!vZ<A!vZ+DQ53!uE7:Q2;!uE6:!uE1:!uEB;!uE1IQ52!$to~!$toy!s%~!s%~!s%~!s%~!s%s7M!#=7D!s$~!s$>S7T!sKE!s$~!s$~!s$KS7UQ7TfIQ4FQ4H!#AS:T!#AS%UQ7T!#AS+V!#AS6!sI$2S7W!#AS6W!#AS9X!#5#%6;Q7UO1S7YQ4F!#6H0F!#AS+Y!sN$T!#AS$!%~S,7Z!#AS&[!#6g,G!#6g'MQ51!#7q-!up'JQ4Lf4Q7VQ!tW+7YQ4J!tO1J!#7q%!t?$!t00K!t0+PQ50!%M],4NQ4OQ4O!%M_>Q4O!%,[44!&0X/Q4O!%Ma/4SQ4~!%-g,4RQ2VQ2V!%EE?2V!t56R!t502V!%-k/4VQ4}!vN-1FQ1GQ1HQ1Ig01OVS7\Q7\Q!&vJ17]!%Ms$4TQ4U!%MsB]!%MsA]!%Ms%^!yc7^!%MsB]O1S7_Q4T!u\$!%4#&4T!y`,_Q!%Mk$`!y[-`!%Mk84U!#H,0YQ4|!wJ/WQ4XQ4X!wJ@4!&4}54W!xY1X!wJ1\Q4{!#>[,!wJ-!wB$K!wE4aQ6pfIQ4ZQ4[!%Cd:p!wE&aQ6p!~,,b!wH7!sI$2S7c!wH7c!~,:d!~,-aO1S7eQ4!&1304!&13+7eQ6;Q6p!~,%f!wP-f!~,'g!wS4[!#@d0_Q4z!#Ay-!u{']Q4^f4Q7bQ!tb+7eQ4]!tZ1]!#Ay%!tJ$!t;6^!t;1cQ4y!#3M-!t;'aQ4b!t;6a!t;1a!#3M%!t;;b!y}1fQ4x!t;7dQ4e!t;6d!t;1d!t;Be!t;1iQ4wg01P4!t=4gQ4h!t=6g!t=1g!&%^$!t=<h!&?f&N!z2%!tE&mQ4v!uZ7jQ4l!tC6j!tC1j!uZ876Q4k!#7>'pQ4u!#7>-oQ1O!%xL:!#7>&1!#7>6o!}c01!#7>1sQ4t!#6/8Q1J!#6&6h!%cG$4qQ4r!#6&:!%cG&h!%cGAh!%cG%i!}`7i!#6&BhO1S7jQ4q!v{1!%lg,j!%cG%!%Ew$!s_$7k!#6&9!%CB,5mO4!s$~!s$>Q1hQ1A!wS$6x!'-L&DO2S7l!'++&DQ1OQ2FO4Q6xQ!s=/2HQ2D!s=6N!sT9S!s=9Z!s=9a!s=9e!tA81!sT91[!sk9lQ2!%|B%!sB5q!uJ9x!s=9|!s=830!s=94!t]837!s=9:!s=9<!s=9?!tA9B!s=9!x$93J!s=9M!s=9!x?93W!sT9[!s=9^!s=9b!s=9!xm93h!s=9k!s=9n!s=9!xh93t!s=9w!s=9y!s=9!y>91s!v`842!sT9w!{K9z!sk98!sk821!{y95!sk9@!sk9!zY94F!sT84!yl94!#3,84R!sT9T!s=9!z'94!#3[84]!s=9a!sk9d!s=9gQ2C!s=6j!sT9o!tA9!z''OQ7lO1O3!s$~!s$>Q6xQ1=f9!s-%Q2L!s7&5!s7'X!s/']!s/'b!sI&>!s7&1O!s@'h!s/'!&+;%!s4&u!s/'y!s`&=!s7&3!sI&f8!s7'!s/&f7!s-&6!s?'@!s/'E!s/'D!s/'K!s/'Q!s/'U!s/'!u3'3\!s/'`!s/'c!s/'f!s/'i!s/'l!s/'o!s/'r!t]&;!s-&:!s?'z!s/'~!s/&1t!s/&44!s8'x!s/'{!sA'!se'22!s/'!u^'4B!s8'!t9&Q4H!s/'!wa&Q4!w6+V!s8'!ug'4!ug'4[!s/'^!s/'!w}&Q4e!s/'!wu'4!ug'!x8+4rQ6O!&Di$3!s$~!s$?5e!'?O%KfJQ1jQ2>!s9$kQ1lQ1m!'FMA:f5!'FO%Q1n!'L_+O5fJQ2<O4g01Q!'G9B:!'M?,JOFO6O4i2F4HZ56pB012Fi2G2SH!s2$Gi2H2S!&bY$Hi2I2HL!s2$Ii2J2HC!s2$Ji2K1B!s1$Ki2L1!s`%Li2M1P!s1$Mi2N1W!s1$Ni2O2pv!s2$Oi2P3st!t'%Pi2Q2l!s?%Qi2R2m!'BX$Ri2S3wb!&X6$Si2T2wr!s2$Ti2U2cs!s2$Ui2V2bb!s2$Vi2W2bh!s2$Wi2X2bp!s2$Xi2Y2bw!s2$Yi2Z2b!tG%Zi2[2b!u5%[i2\2b!u6%\i2]2b!u7%]i2^2b!u8%^i2_4bod!&Yv$_i2`1S!s1$`!s+$8o").
Qed.

(* ===================================================================== *)
(** ** the inline arrays *)

Lemma jg_arr16 : forall (m : mem) S cs (o n : nat) b off stride cnt,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= off -> off + stride * (cnt - 1) + 2 <= Z.of_nat o + Z.of_nat n -> 0 <= stride -> 0 <= S ->
  S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  MemRel.cells psegs m (S + off) stride 2 cnt (arr_get (arr_u16_of (bor b) off stride cnt)).
Proof.
  intros m S cs o n b off stride cnt H C L F1 F2 ST S0 SH i Hi. unfold arr_u16_of. rewrite arr_get_init.
  replace (S + off + stride * i) with (S + (off + stride * i)) by lia.
  eapply jg_u16; [exact H | exact C | exact L | nia | nia | exact S0 | exact SH | reflexivity].
Qed.

Lemma jg_arrs32 : forall (m : mem) S cs (o n : nat) b off stride cnt,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= off -> off + stride * (cnt - 1) + 4 <= Z.of_nat o + Z.of_nat n -> 0 <= stride -> 0 <= S ->
  S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  MemRel.cells psegs m (S + off) stride 4 cnt (arr_get (arr_s32_of (bor b) off stride cnt)).
Proof.
  intros m S cs o n b off stride cnt H C L F1 F2 ST S0 SH i Hi. unfold arr_s32_of. rewrite arr_get_init.
  replace (S + off + stride * i) with (S + (off + stride * i)) by lia.
  eapply jg_u32; [exact H | exact C | exact L | nia | nia | exact S0 | exact SH | apply swrap32_mod].
Qed.

Lemma jg_arr8 : forall (m : mem) S cs (o n : nat) b off stride cnt,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= off -> off + stride * (cnt - 1) + 1 <= Z.of_nat o + Z.of_nat n -> 0 <= stride -> 0 <= S ->
  S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  MemRel.cells psegs m (S + off) stride 1 cnt (arr_get (arr_u8_of (bor b) off stride cnt)).
Proof.
  intros m S cs o n b off stride cnt H C L F1 F2 ST S0 SH i Hi. unfold arr_u8_of. rewrite arr_get_init.
  replace (S + off + stride * i) with (S + (off + stride * i)) by lia.
  eapply jg_u8; [exact H | exact C | exact L | nia | nia | exact S0 | exact SH | reflexivity].
Qed.

Lemma init_arrays : forall (m : mem) S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B,
  rw_cells psegs m S (ZdInitRawU.di_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  0 <= S -> S + 5968 <= 2^64 ->
  DS6u.ds6u_arrays m S (twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitRepU ()) [] "#%a;p%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;S19Q10Q11Q15!sE%:O1pB1000g002]S1;g003;S1<Q1:O1S1=Q!s%-g003[S1>Q!s%-g0049Q1;!s%>g005Wg006bS1?fFfEg007oS1@fDf4f9f8f7f6f5f3f2f1f0O;O4g009ES1Ag009_S1Bg00:>S1CQ1:fEO2g00:^g00;=g00;Zg00<8g00<Vg00=4g00=RO1!s$,S1DO3g00>0S1Eg00>LS1FfGO2Q!s5%jS1GfHg00?GS1H!v{2?eS1I!s4$!s++I!s2'!w;&JO1S1KO1S1L!t?'M!tN1N!u&$@JQ!t,&!s_&O!s6$!wi$PO2S1Q!sM$OeS1Rg01RcS1SQ1?fJQ1GfIQ!ti,!t^2!st&T!t<'U!s/'VO2!s\$!y+$Wg00QHS1XQ1Xg00QgS1Y!sM%Z!sK$!uU2I!y:&!u=/[g01SlS1\!xD$1UDg00JmfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f4OAS1]O1O2O7g00RFS1^Q!uQ7IQ!u2,_O2Q1WQ1ZQ1[Q!t@'VjQ!so'S1`Q!sm:!vC/!uI/4!t&'a!uI,b!s/'c!t>,!v'53!u~1d!t_+XP!t_-eQ!uN=!t6+f!t6,!sm,Z6!sm-g!uN>!we/!uZ+!z>$hO1S1i!tt/j!s/'k!uQ0aO1S1l!tI+[\!tI-m!u8>!su+n!su,!sm,]@!sm-o!w`A2Q!|-/S1pO2Q1O!tn'6O1S1q!t#+^d!t#-r!t#D!vE+L!t0,!t6's!u/&X!s%$Z!s;%t!yv/`F!t;-u!wKPh!t>3!t,%v!}9&3O1!tD$YO1!t?/a!uT/wO2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2g01cCS1~fJfIQ1@fHf8!|u-!#6D$4O;S20!u['!s%~!s%~!s%~!s%~!s%~!s%~!s%St!{N7!s$~!s$~!s$~!s$~!s$3S21!x4U!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%N2!$$-E!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$IS22fHQ1VQ1WQ1[f3g00^\S23Q19g00_6S24O1g00`@S25Q24g00k3S26Q22g00l=S27fHQ21Q22O3O2O2O2S28g00N1S29Q1BQ1DQ1Bg00mPS2:g00mjS2;!sX&2S2<f0O2i201npB0120!sY$BQ1^Q1Ag00nAS2=g00naS2>f1f0O2g00oAS2?O3Q2:f2f1O2!%%J$S2@Q2:!sK%Q1AQ2=Q2>!sG%Q2?O3S2A!sO%Q2AQ2:f3f2!sa'g00oa!s`%f1n20010!s#$12!s-%0i211m!tp$1!tv%S2!tv%BQ2@pB1!s>$1!s>$Cf0Q2<Q1DQ23!tR$?O2S2DO3i222H0pB2122Q!%%S$HO2S2Ef2O6S2F!uh%bRS2Gg00i7S2Hg00c^S2IO3S2Jf0Q2Jg00dDS2KQ2GQ2H!s+$Gp-0f0g00d`S2Lg00\kS2MQ2Li231cn011230003!u@'41e!u:$4g00e=S2NQ2If0O6Q!sc$eYQ2Lf0O2S2O!tz%i253Heq!s3$5i261x!se$6S2PQ1Eg010DS2QQ2!ye$RQ1VO2dQ!sB$Q1G!s%$Vg00RaS2SQ1Wg00S^S2TQ1[!$vh&O2S2UO2S2VO2Q1OO2Q1GQ2RQ2QQ22!sE%W!sz-FQ1WO2dS2Xg010dQ1A!wM$EQ1DO3!s4$;!sa$EO1S2YQ2QQ1DO1S2ZO3S2[g011K!x%$;!s`%O1!sI$AQ1;O1!xB%g!zH%!sp&f1!sI$f0O1!t-&B!yA$3g012M!yL%O3i271y!v7$7!v=%Q2EQ2YQ23!sl$YO2!y%$Z!s7'ZO2O<f2O4S2\Q!te$30S2]!tz&^!u`&2ZO2S2_Q2]!yH&JO2S2`O1S2a!sI'QQ2`!vD%bg013UQ1OQ1PO2S2cg014=S2d!vS$!vw$!v^%PO2Q!s<&Q!{j'!|S'e!sK'OO2S2fQ2Mg014Y!s|%f1O3pB!y^%82Ha!ua$8S2gQ!sP$!sa'!s{/!sF$h!$|-$5=S2ig015]S2jO1Q1<Q2jO1g016IQ1;f!u<$kg016gS2l!wX$g017ES2mg017iS2n!s;'8TS2og0193S2pQ2pg019SS2qg01:3S2rQ!sQ&Q2oQ!sG$Q!sB%WS2s!t[%;BS2t!xu$FO2g01;eS2ug01<L!s;$3O2S2vO4g01<oS2wO7S2xg01=OS2yQ2pO1Q2xO8g01>1!t;,qO2S2zg01>Sf0f2Q2D!#49$g01?Ef0f2!#4;%dg01@1!tL%f1O3O4S2{i294__ff!|y$9i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!#4@$<!sr$EQ1F!#5V$!s0$1!wN0<f0fOf7O2i2=7__arith!sp$=i2>7__sat1!#4N$>i2?!s7&1!s7$?i2@5cstr!sF%@i2A4cstr!s4$Ai2B3HL!sA%BS2|Q!{9$Q2^Q2_Q2aQ2bQ2cQ2eQ2gQ!xy$Q2iQ!xo/Q2kQ!x^&Q2m!x%7Q!x@9Q!x;'@PS2}!t$$vQ!xD&NO2O3Q!xA$A!}&%!s>%!{n$8O3S2~O4Q!xG$30Q!xB+!t6>Q!t1&!t72!%,@12Q!%7B&!#<R%31!tX%!sT5!%,t-i!#=2332!u8&Q!tx+O8Q2zQ2{!y8%!y+%!x{%!xs1Gf0!uw$!}A$S33!#73'f1Q31O2Q32!sC&!y646O2S34!y-%!x{%!xp%!xg%!x_%!xX&35OAQ1RQ1`Q1}Q!%-g%20!#=t$fHQ1_!#?>&Q28Q2F!#7h%2RQ1_!#8s3_Q!#8N+!#8>%XQ2|Q!t3+eQ1|!t37c!t3$d!t36c!t34cQ2SQ1WQ2TQ1d!#9v+O2S36!tK@gQ1{!tK7f!tK<f!tK4fQ!t3BmQ1z!t37k!t3$l!t36k!t34k!uX-l!uX17!tK@oQ1y!tK7n!tK<n!tK4nQ!t3BrQ1x!t37pQ1OQ1q!t36pO2dQ1AQ2Gg00c8S38Q2IO3S39f0Q39Q!#AA$38!#AA,Q2MQ2LQ2L!#A22!#A,$Q!#A$-Q!#@t&!s+$5!#@h%3:!uK-p!vp$O!vp$q!vp/!u`2PQ2fd!ud0uQ1wg01d[!uf'!$'zU!s%~!s%~!s%~!s%~!s%~!s%~!s%222!#9?2!s$~!s$PS3;!sKE!s$~!s$~!s$KS3<Q3;fHQ1s!#;a+3Q19Q24O1Q25Q24Q26Q3;Q27fHQ!sU$!#S`'3=Q!#S[,Q2:Q2;!sI&2S3>f0O2!#SL%2BQ2Cf0Q3>Q1DQ2DO3!#5<$Q!#P|%3?Q!#5:$2QQ3<O1S3@Q1s!#7v3s!#=&%W!#NR$3@!sV$;O1O2S3A!#8-+!#Cvu!#Bq`s!#BP7!%JR12Q1K!wi7B!#BUW!#BC01sO2Q3B!#BC5Q!#B;JCOAg01f4!#93&!yQ+v!%K%+[f3Q3=Q3?!w~&3@Q1v!x54vQ2S!sZ+2U!#:X$!#:f&Q!x7&!#Sc'!s?'!#:j$COAO4!s$1g01gK!%K[$]O3ei2C2SH!v#$Ci2D2S!#<V$Di2E2HL!s2$Ei2F2HC!s2$Fi2G1B!s1$Gi2H1!s`%Hi2I1P!s1$Ii2J1W!s1$Ji2K2pv!s2$Ki2L3st!t'%Li2M2l!s?%Mi2N2ml!s2$Ni2O3wb9!s3$Oi2P2wr!s2$Pi2Q2cs!s2$Qi2R2bb!s2$Ri2S2bh!s2$Si2T2bp!s2$Ti2U2bw!s2$Ui2V2b!tG%Vi2W2b!u5%Wi2X2b!u6%Xi2Y2b!u7%Yi2Z2b!u8%Zi2[4bod!#Uq$[i2\1S!s1$\!s+$1o").
Qed.

(* ===================================================================== *)
(** ** window / prev / head / pending_buf from their grants' bytes *)

Lemma whole_sl : forall (m : mem) A b (k : nat), rw_cells psegs m A [CB k b] -> length b = k ->
  rw_cells psegs m A [CB k (sl b 0 k)].
Proof.
  intros m A b k H L. unfold sl. change (skipn 0 b) with b.
  replace (firstn k b) with b; [exact H|]. symmetry. apply firstn_all2. rewrite L. apply le_n.
Qed.

Lemma blk_bytes_cells : forall (m : mem) A b (k : nat) n,
  rw_cells psegs m A [CB k b] -> length b = k -> Z.of_nat k = n -> 0 <= A -> A + n <= 2^64 ->
  MemRel.cells psegs m A 1 1 (arr_len (blk_bytes (bor b) n)) (arr_get (blk_bytes (bor b) n)).
Proof.
  intros m A b k n H L E A0 AH. unfold blk_bytes. rewrite arr_len_init. intros i Hi. rewrite arr_get_init. cbv beta.
  pose proof (whole_sl m A b k H L) as H'. rewrite Z.mul_1_l.
  eapply (jg_u8 m A _ 0 k b); [exact H' | reflexivity | lia | lia | lia | lia | lia |].
  unfold init_u8. rewrite Z.add_0_r, Z.add_0_l. reflexivity.
Qed.

Lemma blk_ush_cells : forall (m : mem) A b (k : nat) n,
  rw_cells psegs m A [CB k b] -> length b = k -> Z.of_nat k = 2 * n -> 0 <= A -> A + 2 * n <= 2^64 ->
  MemRel.cells psegs m A 2 2 (arr_len (blk_ush (bor b) n)) (arr_get (blk_ush (bor b) n)).
Proof.
  intros m A b k n H L E A0 AH. unfold blk_ush. rewrite arr_len_init. intros i Hi. rewrite arr_get_init. cbv beta.
  pose proof (whole_sl m A b k H L) as H'.
  eapply (jg_u16 m A _ 0 k b); [exact H' | reflexivity | lia | lia | lia | lia | lia |].
  f_equal. unfold init_u16. replace (2 * i + 2 * 0) with (0 + 2 * i) by lia. reflexivity.
Qed.

(* ===================================================================== *)
(** ** the z_stream new_stream left (ZdInitRawU.zs_st after deflateInit2_'s state store) *)

Lemma cell_rw8 : forall (m : mem) a v, MemRel.cell psegs m a 8 v -> wr_at psegs m a 8 -> rw_cells psegs m a [C8 (Z_to_bv 64 v)].
Proof.
  intros m a v C W. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C8 psegs m a v C); lia | exact W].
Qed.

Lemma cell_rw4 : forall (m : mem) a v, MemRel.cell psegs m a 4 v -> wr_at psegs m a 4 -> rw_cells psegs m a [C4 (Z_to_bv 64 v)].
Proof.
  intros m a v C W. pose proof W as (W0 & W1 & _).
  split; [apply (CellBridge.cell_ro_cells_C4 psegs m a v C); lia | exact W].
Qed.

Definition zeros112 : list byte := repeat (Z_to_bv 8 0) 112.

Ltac zf HZ WZ :=
  first
    [ apply cell_rw8;
      [ first [ eapply st_C8; [exact HZ | reflexivity | zc | modeq]
              | eapply (jg_u64 _ _ _ 0 48 zeros112);
                [exact HZ | vm_compute; reflexivity | apply Nat.leb_le; reflexivity | zc | zc | lia | lia | modeq]
              | eapply (jg_u64 _ _ _ 88 24 zeros112);
                [exact HZ | vm_compute; reflexivity | apply Nat.leb_le; reflexivity | zc | zc | lia | lia | modeq] ]
      | eapply wr_at_sub; [exact WZ | lia | lia | lia] ]
    | apply cell_rw4;
      [ first [ eapply st_C4; [exact HZ | reflexivity | zc | modeq]
              | eapply (jg_u32 _ _ _ 0 48 zeros112);
                [exact HZ | vm_compute; reflexivity | apply Nat.leb_le; reflexivity | zc | zc | lia | lia | modeq]
              | eapply (jg_u32 _ _ _ 88 24 zeros112);
                [exact HZ | vm_compute; reflexivity | apply Nat.leb_le; reflexivity | zc | zc | lia | lia | modeq] ]
      | eapply wr_at_sub; [exact WZ | lia | lia | lia] ] ].

Lemma init_zsrep : forall (m : mem) pv S, rw_cells psegs m pv (ZdInitRawU.zs_st S) ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 -> zsrep m pv S zstrm0.
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitRepU ()) [] "#%8ep%1p%2p%3p%4p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1S1:g002;S1;Q10Q11Q!sP%<O1S1=O1pB1000g002]S1>Q1>g005WS1?g006bS1@f2f1g01h^S1Af0O1O4g014=S1Bg00>LS1Cf2O2g009ES1D!sg%f8S1Ef3g00?GS1F!tA&GO2Q1CO3g00>0S1Hg00>jS1If4g00@JS1JQ1F!uV$!uN&KQ1GO2S1LO2Q1JQ1K!sF$!uP$MO2S1NO2f3Q1?Q1@f6f5Q1Af4!to%0RFS1Og01j4S1PQ1@f7f6Q1Af5!u7&k@S1Q!s>&g010DS1Rg01lGS1S!sN'1!sR&mUS1Tf8!sQ&niS1UO4f0Q!t#%9f8Q1Af7O1O4Q!sz%:f9Q1RQ!sp%8!sp,0OeS1V!u#&;Q1If:!uh'!xC&?eS1WQ1W!uy+X!sd%S1YO1S1ZO2S1[g01D9S1\g00_6S1]g00`bS1^g00alS1_Q19f9O2O1S1`g015=S1aQ1]O1O3O4Q1O!tO2!vi$bQ1\Q1]Q1^Q!sg$!tf-W!s%72!s+-!s/+!u&&cO1S1d!u/'e!uv&!s$2S1f!tq%gQ!tl-S1h!to5!v@,!t4$4!sk/iO2S1j!u3L!s;+!td<k!td%l!td1m!tdA!v++!ux&n!st'o!s,%pO2S1q!tt4CO2S1rO1S1s!t=,S1tO4S1u!t@8!~>$vO2S1w!st2g020@S1xQ1UO1O2O1!u71y!su8oO1S1zO2S1{!su51\S1|!su:}!wlDn!vs/~O2S20!t1%g00gmS21!t6+39S22!t6923!w>Dc!t0$24O1S2!}k$S26O2S27!uG54VS28!t7:9Q1Og025oS2:Q1>!s%$OQ1DQ1;Q1>O1g026Ig027]!sg%1S2;g00`@S2<Q1>f0O2O!#49&<Q1If;Q1FQ25O1S2=O2!t[2!sU$!tP0O2i202mapB0120S2>O2S2?Q1OQ2:Q1!s%$!s/G!vL+@Q1If?!yy$!tJ+f4!tB1!sT5G!sT+21f3!sT/S2@!sW7FQ!w@%A!t5/!uQ0S2B!s_917O1S2C!t@/1!s_1DO4!s\5!xg+d!yu+2E!tL/0!sk1FO4O2!s$%i212rs!w$$1O2i222ao!s4$!sB$32n!s4%3O2i242ai!s4$!w`$52n!s4%5S2GO2S2H!uH$OQ1HQ1CQ!}++Q1B!s3'Q1NO2O2!sN1|!sN/|!sN<!zd+Q1B!s3'!sN3g0294!#;\,!#56$X!v/%IO1S2JO2S2KO1S2LQ!|o+!sx$!s3%Q2K!sx+BQ1Cf:O2S2M!{^'>Q1Ef:Q!#=L'S2N!tm$!};$LO2!t_$S2OO2S2PO2S2Q!w-'S2RO2S2SO2S2TO2S2UO2S2VO2S2WO2S2XO2S2YO2S2ZO2g029QS2[f;Q1[f9g00]GS2\f;f:Q1Af9O1Q1Zf9f9f8g00^\S2]!}J$]O1Q2<!xb$`!u=%Dg00bRS2^g00i7S2_g00c^S2`O3S2af0Q2ag00dDS2bQ2^Q2_!s+$^p-0f0g00d`S2cg00\kS2dQ2ci261cn0112600030!s#$i271e!xx$7g00e=S2eQ2`f0O6Q!sc$eYQ2cf0O2S2fi281HpB2128i293Heq!s3$9i2:1x!sj$:S2g!y1'ZO2dQ2]!w>&9!x]&O:g02:iS2h!v/%!{g%Y!xT%iQ1[Q1Gf0g013US2jQ!#Ah&2k!xA%Q1KO2S2l!t3'!sB$m!sB'LO2!#D+$!s+%S2n!sN'!s\$oQ2dg014YS2p!t$%f1O3pB!u~%;2H!#4[$;S2qQ!sS$!sd'!s~/!sF$rQ!tj&MO2S2sQ!t_,!s7$t!t_'!yg$u!tb1v!t&&!tR&M!tR,!tL'w!tL1N!tL3xg02<@f>!uu&y!sO%f>O2Q2m!s\'Ef@!sF&z!v43{!wZ$ag015]S2|O1g003;S2}Q!s3%16IS2~Q1>f1O2S30g016gS31!#9-%1:3S32g017iS33!s;'8TS34g0193S35Q35g019SS36g01:WS37Q1>g01<LS38!tM$3O2S39g01;eS3:g01@PS3;Q1>Q!s<%BS3<!sO$ZO2O3S3=O4g01<oS3>O7g01>1Q!tK&Q36O2S3?g01>Sf0f2Q2]g00nAS3@g00oAS3AO2S3BQ1DQ3@g01?Ef0f2O2Q3AO3dg01@1!t9$Cf!#<'$3Ci2<4__ff!{G$<i2=8__varmap!s8$=i2>5__wit!s5$>i2?4__x1!x0$?!sr$Hf0Q1If0!u7$S3D!wK$12?f0f@O1i2@7__arith!sh$@i2A6__sat9!s6$Ai2B7!s6$10!s7$Bi2C!s7&1!s7$Ci2D!s7&2!s7$Di2E!s7&3!s7$EQ2kQ2nQ2qQ2rQ2sQ2vQ2wQ2xQ2yQ!xs'!xa$Q!xi&Q30Q!xU&Q32!v~,4Q!xA$Q36Q!x7$Q!wo&=Q!wj&GO2S3EO3Q3:!sB'9!sB&2i!x-%FO4Q3>O7Q3?Q3C!vv%!vj%!va%!vY/Q1IQ3D!#7P%If0!sk$S3G!vb1!vW%!vM%!vB%!v7%!v+%!uy&!uX2g01BQS3H!uO&!ubH!uY%CO2S3I!uW$E!uA&S3J!uD;Q2mf!x#%@S3KO9O5Q1VQ1hQ2ZQ!#8i$bQ1fQ!#8e1MQ1fQ1ff8Q!#8b4gO2O2Q2gQ2t!#6U+!sV$!#6V%Q!#6Q%2i!t'$Gf0!xn~9!xX61M!xX%L!xXN!|3+MO2S3M!xOV!{J~!{J$LQ!{?+!{%TM!{%%!zwX!yL-mQ2Y!yL&jQ1k!yL3iQ1kQ1k!yL8l!yL'!#8d%i!#='-!s^$!yT6j!yT~!yT=!#3-%N!yTW!~}$O!yT~!yT[N!yT^O!yTiuQ2X!yT&qQ1C!yT3p!y-$C!yT8sO2O2S3P!yW-p!yW1!#@,$O2S3Q!yZ1q!yZ~!yZ=p!yZ%R!yZWpO2S3S!yZ~!yZ[R!yZ^S!yZiyQ2W!yZ&w!#Ov&g02=1S3T!yd-g00QgS3Ug00QHS3VQ!s%~!s%VUO1!s$QS3W!sKE!s$1S3Xg02>GS3YQ1v!vJ'!|l6g00k3S3ZQ3XQ1\Q1=g02?_Q1<Q1Cg02@B!s1%!{7%[!sI%Q!s/~!s/~!s/~!s/~!s/YaQ1=O1O3!s$QS3\!sKE!s$22!#U{%!ym'g02A5S3]!#8$&3UO2!#7o%!y|$g00l=S3^Q3YQ3UQ3X!sj&3dS3_g009_S3`Q3`!#X}%3@g00naS3af1f0!#MB%g00mPS3bf2f1!#Pd&S3cQ3b!sK&!s_$Q3a!sG%!sZ$S3d!sO%Q3dQ3bf3f2!sa'g00o!t,&f1n2001!#W;$120!#WD&F1mpB012Fi2G1n!s1$GS3eQ!ty%3cpB112F!s+$GS3ff0g00mjS3g!uZ&2g00:>!wd$YO2S3hQ3BO!#M6$8S3i!#:x&R!~|$Q1vO2d!s:'I!}w$!#KJ$!sH,RQ3XO1O2S3j!sR$!#8K\g017ES3k!#8P8!#8g?Ig02B@S3lQ39!#KS'mg01=OS3nQ35!#9QC!#L8$!sc,oO8!#9KEBQ1Cf0O2S3p!#Vs%!v$$q!#WF,?f0f@f=O2S3r!#9]FS3s!#<0`!v^W!#Vf+A3S3t!s4$!#?$$KO2S3uQ1<O3!#<b%!sD%uQ19O3S3v!vP+wQ!w0I;!t@/Q3IO3S3x!#R{&!vF$y!t8&!t&'!wQHH!#@E%!#c?'3z!zt'If1!#jF$!#ko$!#\-0!wf%;O2S3{!wfI|!#Cv,!#g1/O@!#Cx-w!#Cx~!#Cx;v!#;g$}!#CxVvO2S3~!#Cx~!#CxY}!#Cx]~!#Cxh}Q2V!#Cx%{!#lH'!#Cs/!#6_$Q3YQ1z!sH'f8Q3_Q!#6U4zO2dQ1DQ2^g00c8S40Q2`O3S41f0Q41Q!#i7$40!#i7,Q2dQ2cQ2!#i$3!uh$7Q!#hv-Q2!#`7$8!s+$9!sH$:S42!{w'z!v2&jO2dQ3sQ!{90|!{9={!{9~!{9=z!{9$43!{9WzO2S44!{9~!{9Z43!{9]44!{9h23Q2Ug02BgS45f;Q20!#s>&g02D?S46!{C0V!s%~!s%?X!#K&D!s$QS47Q3W!}^$~!uh'!#UD63Z!sM$\!#E/3Q!#E&+47!#E&/WQ!#D}$!t0$!#D}+48Q3eQ3ff0Q3g!sC&2Q!#BY049Q!}V&RQ47O1S4:Q1~!#B\0~Q1FQ14O1S4;!#Bd$4:Q1RQ3WO1O2S4<!~,&!#>}v!#=tY!}x%~!}x%!#j=&2AO2S4>!#=|U!#=j1~O2!ss$!#=j3Q!#=bI4?!#5O+!#{{&!#|`$2CO2S4@!#5Z320Q4;!#5Z~!#5Z$4=!#5DV~O2S4A!#5D~!#5DY!xh'4;O2S4B!#5OZA!sg$Q!#o_fQ!#oZPI!w[$B!u#B!#aK%4;O2!#oT'4C!#6o'9Q2T!#?&$27!$'|'!#?&0!#4J'26!sH'f8Q48Q49!~g&4:Q26!~v026!#8^$!~^+!{<08!#=e;27!#=e~!#=e:26!~k%D!{GV26O2S4E!{G~!{G[D!#=e]E!#=eh?Q2Sg00CTS4F!w/$>Q1CQ1V!$:B,Q2;Q2!#we+4G!$:0'!$<&%2=O2S4HQ1tO4!#;X&>O1Q4GO2!zx%4H!#jR42=!#jR'!#j:-2=!zN$!#j#04H!z3~!z37yO3S4I!z'W!v&$J!z'~!z'[I!z'^J!z'dO4O4!z/$HQ2RQ4FQ1:Q2GQ1r!s2&!$?fI?Q1If!zG%!z,%!s@4!z2$@!s@62AO2Q!$>t0!s@'CO2Q!$>U,!s='EO2Q!$>#-!v5$1!s-&!s6'3!s-&4!uBB!tC+>Q1If=!u97!s@'!$Ae-Q1r!$?_/4K!sX6!uQ6!s@'!uQ2!s='!uQI!uI9!t2+=Q1If<!u@7!s@'GO2Q!u$1!s@&!#B^$!sZ7!u$3!s='!u$A!tx0!sy+!$GX&!to5!s@'!to5!s@&!to6!s@'C!sZ+!s=0!to9Q1rQ!$TJ3CO2S4L!t,2!sC'GO2S4M!t0$S4N!sF4!#G,$O!sc$S4P!sF5!t'$Q!sf&R!sC2EO2S4S!sc&TO2S4UO2S4V!#7O'LQ1C!#WH;!#7U&_Q3i!#K?+!#WC$C!#K<0C!#V'43Q!#?//4L!#7z~!#7z+x!#G:V!vc$W!#7l~!#7lX3x!#7l]W!#>qg4NQ4VQ45f;Q4MQ1CQ!#UI1!yD+G!yD/!#]a1G!yD1G!#Hq%!#\I7CQ!#Mh$S4X!yW1M!#Mk~!#Mk'!#>S+EO3S4Y!yeW!~2$Z!#>S~!#>SYYQ!#Mn\Z!#Mn]!#LN+4PQ4U!#4'%O!#4'=2A!ye=2A!#LI0A!#4'DO!#E#~!#E#44>O3S4[!#E#VAO2S4\!yR~!yR[[!#49]\!#49hRQ4T!#49%Q!#49=2C!yR>!#:W02C!#494!#3~2Q!#3~~!#3~5!#R`$!$-C$4]!yZWCO2S4^!yZ~!yZ[]!#4-]^!#4-d!#3}$S!#3}4!#YH+E!yQ%!#YC2EO2d!#A9&I!sL$!#YC2!#3x2S!#Y-~!#Y-;E!yL%_!yLWEO2S4`!yL~!yL[_!#4$]`!#R%g!s$1Q1VQ1!$ed'!|{$aQ2uO2S4bQ1OQ!s+/!sN%2L!sN&c!$];%2KO2S4dO2S4eQ2QO2S4fO2S4gO2Q1VQ!sv$!#blf3!#W{BQ4a!#bd&Q2]!$cX$O2S4hO4S4i!tZ$bQ4gQ!s2,f!s2'eQ2Q!s/$cQ4d!$`&%2JO2!$`#+!s4$4d!$^G-!$_n/2J!$_n2!$_k/2K!w{$!$_k'!v/`g02EU!v7$!$,r'1Q2IO1O3O2!vIJc!vI'i2H!$\#$!s6%Hi2I!s6%!yo%IQ4h!y=%2MQ2P!|/a!#pz9m!#pz+m!#o|Gp!$3P%1!vs0?Q!$38H!uC$NQ2O!uCF!uF4g01B3Q1>Q!$cg$2O2f!x'+O4!uaD!$7SW!xA$!$c|$!$|@%2S4j!xQ+!vZ'!t&:J!sH,oO8O8!sWD!#7Q@g01Bo!yx,S4k!swaIQ3lQ!uD54kO8!t|%!x|?i2J4__x!#WX$J!wx&3q!$i='!$>i+!}i&1DQ1>!$55$3!y[&3!#{3%>f3!s=$!sV/!yt/!s+$Jf0f@Q2zf1f<f=O5!z-H!|Bw!#z>,w!#y@Nf1!$8A+!#y8U!#92/2Re!#9H4O4Q1Tf;!%1i$UO4ei2K2WZ!tX$Ki2L2_H!s2$L!$C>$!$C</!s/&!t9$8i2M2P!sR%Mi2N2P8!s2$Ni2O2P!#6b$Oi2P2H!t&%Pi2Q1S!s1$Qi2R2pv!s2$R!s+$Fo").
Qed.

(* ===================================================================== *)
(** ** the twin's model invariants, and srep_atI0 *)

Lemma init_srepI0 : forall (m : mem) (L : N -> option block) (HA : Z -> option Z) S body bW bP bH bB
    (b0 bw bp bh bb : N) cs wr wb9 ml lv st0 pv W P H B (kW kP kH kB : nat),
  rw_cells psegs m pv (ZdInitRawU.zs_st S) ->
  rw_cells psegs m S (ZdInitRawU.di_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  init_u64 (bor body) 56 0 = 0 ->   (* zlib 1.4 (STATEMENT CHANGE, as init_scalarsI): gzhead is not stored *)
  rw_cells psegs m W [CB kW bW] -> length bW = kW -> Z.of_nat kW = 2 * Z.shiftl 1 wb9 ->
  rw_cells psegs m P [CB kP bP] -> length bP = kP -> Z.of_nat kP = 2 * Z.shiftl 1 wb9 ->
  rw_cells psegs m H [CB kH bH] -> length bH = kH -> Z.of_nat kH = 2 * Z.shiftl 1 (ml + 7) ->
  rw_cells psegs m B [CB kB bB] -> length bB = kB -> Z.of_nat kB = Z.shiftl 1 (ml + 6) * 4 ->
  0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 -> 0 < S -> S mod 8 = 0 ->
  ((0 < S /\ S + 5968 <= AddrU.img_lo) \/ AddrU.img_hi <= S) -> S + 5968 <= 2^47 ->
  ((0 < W /\ W + 2 * Z.shiftl 1 wb9 <= AddrU.img_lo) \/ AddrU.img_hi <= W) -> W + 2 * Z.shiftl 1 wb9 <= 2^47 ->
  ((0 < P /\ P + 2 * Z.shiftl 1 wb9 <= AddrU.img_lo) \/ AddrU.img_hi <= P) -> P + 2 * Z.shiftl 1 wb9 <= 2^47 ->
  ((0 < H /\ H + 2 * Z.shiftl 1 (ml + 7) <= AddrU.img_lo) \/ AddrU.img_hi <= H) -> H + 2 * Z.shiftl 1 (ml + 7) <= 2^47 ->
  ((0 < B /\ B + Z.shiftl 1 (ml + 6) * 4 <= AddrU.img_lo) \/ AddrU.img_hi <= B) -> B + Z.shiftl 1 (ml + 6) * 4 <= 2^47 ->
  P mod 2 = 0 -> H mod 2 = 0 ->
  let D := twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B in
  dsk_blocks L D S (DSLayout.DSP pv W P H B) -> dsk_apart pv S (DSLayout.DSP pv W P H B) D ->
  srep_atI0 m L HA pv zstrm0 D S (DSLayout.DSP pv W P H B) 0.
Proof.
  intros m L HA S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B kW kP kH kB HZ HC HL HZ56
    HW LW EW HP LP EP HH LH EH HB LB EB WR WB ML LV P0 P8 PH S0 S8 IS SU IW WU IP PU IH HU IB BU P2 H2 D BLK APt.
  assert (I0 : 0 < AddrU.img_hi) by (vm_compute; reflexivity).
  pose proof (Z.shiftl_nonneg 1 wb9) as SW. pose proof (Z.shiftl_nonneg 1 (ml + 7)) as SHs.
  pose proof (Z.shiftl_nonneg 1 (ml + 6)) as SL.
  assert (SW1 : 0 <= Z.shiftl 1 wb9) by (apply SW; lia).
  assert (SH1 : 0 <= Z.shiftl 1 (ml + 7)) by (apply SHs; lia).
  assert (SL1 : 0 <= Z.shiftl 1 (ml + 6)) by (apply SL; lia).
  clear SW SHs SL.
  unfold srep_atI0, dsk_wr, dsk_invI, dsk_bytes, dsizesUI, DS6u.ds6u_windowA, DS6u.ds6u_prevA, DS6u.ds6u_headA,
    DS6u.ds6u_pendA.
  change (ds_window D) with (blk_bytes (bor bW) (2 * Z.shiftl 1 wb9)).
  change (ds_prev D) with (blk_ush (bor bP) (Z.shiftl 1 wb9)).
  change (ds_head D) with (blk_ush (bor bH) (Z.shiftl 1 (ml + 7))).
  change (ds_pending_buf D) with (blk_bytes (bor bB) (Z.shiftl 1 (ml + 6) * 4)).
  split; [exact (init_zsrep m pv S HZ P0 P8 PH)|].
  split; [reflexivity|]. split; [exact S0|]. split; [exact S8|]. split; [lia|].
  split; [change (ds_gzhead D) with 0; unfold gzh_addr; reflexivity|].
  split; [exact (init_scalarsI m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia) HZ56)|].
  split; [exact (init_arrays m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia))|].
  split; [unfold tree_lens; repeat split; reflexivity|].
  split.
  { unfold dsk_rangesI. change (ds_status D) with 42. change (ds_pending D) with (init_u64 (bor body) 40 0).
    change (ds_bi_valid D) with (swrap32 (init_u32 (bor body) 5940 0)). change (ds_wrap D) with wr.
    change (ds_w_bits D) with wb9. change (ds_hash_bits D) with (ml + 7). change (ds_level D) with lv.
    pose proof (init_u64_range (bor body) 40 0). pose proof (swrap32_range (init_u32 (bor body) 5940 0)). lia. }
  split.
  { change (ds_w_bits D) with wb9. change (ds_hash_bits D) with (ml + 7).
    change (ds_w_size D) with (Z.shiftl 1 wb9). change (ds_w_mask D) with (Z.shiftl 1 wb9 - 1).
    change (ds_hash_size D) with (Z.shiftl 1 (ml + 7)). change (ds_hash_mask D) with (Z.shiftl 1 (ml + 7) - 1).
    change (ds_hash_shift D) with ((ml + 7 + 3 - 1) / 3). change (ds_lit_bufsize D) with (Z.shiftl 1 (ml + 6)).
    change (ds_pending_buf_size D) with (Z.shiftl 1 (ml + 6) * 4).
    unfold blk_bytes, blk_ush. rewrite !arr_len_init. rewrite !Z.shiftl_1_l.
    repeat split; try lia; f_equal; lia. }
  split.
  { unfold blk_bytes. rewrite !arr_len_init.
    split; intros i Hi; rewrite arr_get_init; apply init_u8_range. }
  split.
  { unfold Segs6u.s6u_segs. cbn [DSLayout.p_window].
    eapply blk_bytes_cells; [exact HW | exact LW | exact EW | lia | lia]. }
  split.
  { unfold Segs6u.s6u_segs. cbn [DSLayout.p_prev].
    eapply blk_ush_cells; [exact HP | exact LP | exact EP | lia | lia]. }
  split.
  { unfold Segs6u.s6u_segs. cbn [DSLayout.p_head].
    eapply blk_ush_cells; [exact HH | exact LH | exact EH | lia | lia]. }
  split.
  { unfold Segs6u.s6u_segs. cbn [DSLayout.p_pending_buf].
    eapply blk_bytes_cells; [exact HB | exact LB | exact EB | lia | lia]. }
  split; [exact BLK|].
  split.
  { cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf DSLayout.p_strm].
    unfold blk_bytes, blk_ush. rewrite !arr_len_init.
    pose proof HC as (_ & WS). change (Z.of_nat (cells_size (ZdInitRawU.di_ok body pv wr wb9 ml lv st0 W P H B)))
      with 5968 in WS.
    pose proof HW as (_ & WW). pose proof HP as (_ & WP). pose proof HH as (_ & WH). pose proof HB as (_ & WB').
    cbn [cells_size csize] in WW, WP, WH, WB'. rewrite ?Nat.add_0_r in WW, WP, WH, WB'.
    rewrite EW in WW. rewrite EP in WP. rewrite EH in WH. rewrite EB in WB'.
    (* r15: the z_stream's 112 bytes, from the stream's cells (all 112 bytes) *)
    pose proof HZ as (_ & WZ). change (Z.of_nat (cells_size (ZdInitRawU.zs_st S))) with 112 in WZ.
    unfold DS6u.ds6u_SIZE. split; [exact WS|]. split; [exact WW|]. split; [exact WP|].
    split; [exact WH | split; [exact WB' | exact WZ]]. }
  split; [exact APt|].
  { change (ds_wrap D) with wr. change (ds_level D) with lv. change (ds_high_water D) with 0.
    cbn [DSLayout.p_window DSLayout.p_prev DSLayout.p_head DSLayout.p_pending_buf].
    unfold blk_bytes, blk_ush. rewrite !arr_len_init. unfold DS6u.ds6u_SIZE.
    repeat split; lia. }
Qed.
