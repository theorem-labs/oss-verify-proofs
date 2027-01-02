(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                             (      ): over                                                                 2 border Require(s) re-pointed at the twin's D17b/ texts, 11 line(s) changed; nothing else differs *)
(* BOTH-image text Both/DUA/Zd/ZdInitRepA.v (b5 (                ), seat of             ,           ), handed in in
                           NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5, seat of             ): a twin by conversion from today's template: Require lines and module paths of bound texts
   made by                     from the ASan template: Require lines, judged literals (            ), call return addresses (            ), line rules.
   pcs LEFT at their ASan value (no pairing yet): none *)
(*              (ASan deflate, deflateInit2_'s whole call,           ): the state deflateInit2_ hands to deflateReset, as
   ZdInitRstA.srep_defA_atI0 of a memory twin (U's                  on the ASan image). The twin is U's
   ZdInitRepU.twinI (DeflInitLib.sIF with every oracle the grant's own bytes, pending_out such that pending_buf +
   pending_out is the grant's junk at offset 32), model only; the cells are A_diStmt.adi_ok's (U's di_ok layout):
   - [st_C8A] / [st_C4A] / [st_C1A]: a stored field; [jg_u64A] .. [jg_u8A]: a field read inside a grant piece
     (ZiInitCellA.piece_u8 .. piece_u64);
   - [init_scalarsIA], [init_arraysA]: the scalars (the six descriptor words at the grant's bytes) and the inline arrays;
   - [blk_bytes_cellsA] / [blk_ush_cellsA]: window / prev / head / pending_buf from their grants' bytes;
   - [init_zsrepA]: the fresh z_stream (48 zero bytes, msg / state / zalloc / zfree / opaque, 24 zero bytes) as zsrepA
     of zstrm0;
   - [init_srepI0A]: the whole entry form, the blocks, apartness, placement and shadow given by the caller. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel Deflate DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require TrInitApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zi Require ZiInitCellA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdRepA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdInitRstA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require A_diStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitCellU. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd Require ZdInitRepU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require KReplay.
Ltac2 kr_t_ZdInitRepA () := KReplay.lz_vm "##|wI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list!sd@N00I:9OSSVerify6Proofs4zlib:api_driver3libAasan_ubsan_agrees8ZlibSpec6zmodel<DeflateState5cstrm00C9!t+Z3Lib4Step8rw_cellsC!tw[4D17b4DUAU6DAUImg5psegsC<!svd3Tr22Zd8A_diStmt6adi_ok!wW25Logic2eq!wq>3nat00C!xx<length!sF23Nat;of_num_uintK!sE16!x\%4uint01!sC27Decimal!sD%7!sD@;!sD@8!sD@:!sD@1C56Stdlib6ZArith6BinInt1Z2le!}6>Z!s`>3add!sa@!}LH!t->powK!xP9x01!}C=prod!{w^2E16MemRel6field!z~k3D6A6Segs6a8s6a_!|%$!ts^8DSLayout:dsl_l!s1$!tyn;TrInitApi6a7dvals6aC!#4qw:set_gzheadC;!u6_2DU2Zd:ZdInitRepU5twinIK!w'g7ds_ptrs!~>4!z731!vCl6ZIface8init_u64!v;g;!v;%CellU3borC!|n78eq_ind_r!wUr6vals_I!~283and01!}kf4cell!wj<3nat!#4F-!sE71I!to<0!#4[<mul!sC<6shift!sF=3sub!yMs5wrap8!s|s:Z_DEFLATED!t%s7swrap32!|Nz32!wE=div!uDy64!uDz16!zc84True00!#BPl!}t,A6st_C8A!#=$9q01I!#EY^5Cells!}s$!#J/-!}V2!#Hw&1K!t:k1C!#Kf?7Z_to_bv!#?T;:comparison!u->!sL/1!sLH3!#7@76!#7@$!xj85False!tS4!y//1!s{89!s_$_ind!#4o<modulo!yn}4A!x@l2!v~H2!uBx7jk_u6!uCn5!#MSu2sl!yW3Peano2le!#M033Nat3add!#H<<bool!#;^,5!yO$8!sw$Na!sf%lebK!sfA1!sf?6leb_le!z[=of_natC4!sF&9micromega;ZifyClasses7rew_iff!sMB5mkrel!|687iff_sym!tW34Znat5Nat2Z7inj!t3$!sI=9is_nonneg!uG<>pow_po!sND2lt!sB<:pow!sf&!wB=list01I!v05:ZM!v;,!t#$!z9$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eK!#5z4!ul-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#5X<!ur%1!#<NC2!v{<8B!uI&C!yL@CZ!sT$Checker_sound!sXA=!sX0C!y`<4find!uzE!vEF7C3!#>9$7tactics<f_equal_help!{P@3!sD@!x8J!y&F4!#<`|1!#:Cl4!#<:|32A!#Q;q;!#K,%_mo!#]T@3!tGx64_mod!vO}16A!#8>A!#A0y!#U2$A!#Tpe5!#hT`!#NO:arr_get!#]Zx?ds_dyn_ltree_fc!t4~!t4+dl!t4~yn_d!uB~!uB,d!uB~te=ds_bl_!u@~!t21!u>{;!t2%coun!{$z7ds_heap!t+y8ds_depth!#4'w9jg_arr16A!t,x:!t,%s32!t-y8!t-%8A!#l,m4DS6a;ds6a_arrays".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation bor := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitCellU.bor.

(* ===================================================================== *)
(** ** cells of a cell list *)

(** a cell's value matters only modulo its width (U's ZdFrameU.cell_mod) *)
Lemma cell_modA : forall (m : mem) a w v v',
  MemRel.cell psegs m a w v -> v mod 2^(8 * Z.of_nat w) = v' mod 2^(8 * Z.of_nat w) -> MemRel.cell psegs m a w v'.
Proof.
  intros m a w v v' C E. unfold MemRel.cell in *.
  rewrite <- (Z_to_le_bytes_mod w v' (8 * Z.of_nat w)) by lia. rewrite <- E.
  rewrite (Z_to_le_bytes_mod w v (8 * Z.of_nat w)) by lia. exact C.
Qed.

(** a stored cell, as an E1 cell of any value equal to it modulo the width *)
Lemma st_C8A : forall (m : mem) S cs o x v, rw_cells psegs m S cs -> cell_at cs (Z.to_nat o) = Some (C8 (Z_to_bv 64 x)) ->
  0 <= o -> x mod 2^64 = v mod 2^64 -> MemRel.cell psegs m (S + o) 8 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegs m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_modA m (S + o) 8 x); [|change (8 * Z.of_nat 8) with 64; exact E].
  apply CellBridge.cell_ov. rewrite <- CellBridge.le8_Z_to_bv. exact R.
Qed.

Lemma st_C4A : forall (m : mem) S cs o x v, rw_cells psegs m S cs -> cell_at cs (Z.to_nat o) = Some (C4 (Z_to_bv 64 x)) ->
  0 <= o -> x mod 2^32 = v mod 2^32 -> MemRel.cell psegs m (S + o) 4 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegs m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_modA m (S + o) 4 x); [|change (8 * Z.of_nat 4) with 32; exact E].
  apply CellBridge.cell_ov. rewrite <- CellBridge.le4_Z_to_bv. exact R.
Qed.

Lemma st_C1A : forall (m : mem) S cs o x v, rw_cells psegs m S cs -> cell_at cs (Z.to_nat o) = Some (C1 (Z_to_bv 8 x)) ->
  0 <= o -> x mod 256 = v mod 256 -> MemRel.cell psegs m (S + o) 1 v.
Proof.
  intros m S cs o x v H C O E.
  pose proof (rw_cells_read psegs m S cs _ _ H C) as R. cbn [csize cbytes] in R. rewrite Z2Nat.id in R by exact O.
  apply (cell_modA m (S + o) 1 x); [|change (2 ^ (8 * Z.of_nat 1)) with 256; exact E].
  apply CellBridge.cell_ov. exact R.
Qed.

(** a field read inside a grant piece [CB n (sl b o n)] of a cell list *)
Lemma jg_u64A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (A_diStmt.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 8 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u64 (bor b) f 0 mod 2^64 = v mod 2^64 -> MemRel.cell psegs m (S + f) 8 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_modA m (S + f) 8 (init_u64 (bor b) f 0)); [|change (8 * Z.of_nat 8) with 64; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  exact (ZiInitCellA.piece_u64 m S cs o n b (Z.to_nat f) H C L ltac:(lia) ltac:(lia) S0 ltac:(lia)).
Qed.

Lemma jg_u32A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (A_diStmt.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 4 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u32 (bor b) f 0 mod 2^32 = v mod 2^32 -> MemRel.cell psegs m (S + f) 4 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_modA m (S + f) 4 (init_u32 (bor b) f 0)); [|change (8 * Z.of_nat 4) with 32; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  exact (ZiInitCellA.piece_u32 m S cs o n b (Z.to_nat f) H C L ltac:(lia) ltac:(lia) S0 ltac:(lia)).
Qed.

Lemma jg_u16A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (A_diStmt.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 2 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u16 (bor b) f 0 mod 2^16 = v mod 2^16 -> MemRel.cell psegs m (S + f) 2 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_modA m (S + f) 2 (init_u16 (bor b) f 0)); [|change (8 * Z.of_nat 2) with 16; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  exact (ZiInitCellA.piece_u16 m S cs o n b (Z.to_nat f) H C L ltac:(lia) ltac:(lia) S0 ltac:(lia)).
Qed.

Lemma jg_u8A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (A_diStmt.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 1 <= Z.of_nat o + Z.of_nat n -> 0 <= S -> S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  init_u8 (bor b) f 0 mod 2^8 = v mod 2^8 -> MemRel.cell psegs m (S + f) 1 v.
Proof.
  intros m S cs o n b f v H C L F1 F2 S0 SH E.
  apply (cell_modA m (S + f) 1 (init_u8 (bor b) f 0)); [|change (8 * Z.of_nat 1) with 8; exact E].
  replace f with (Z.of_nat (Z.to_nat f)) by lia.
  exact (ZiInitCellA.piece_u8 m S cs o n b (Z.to_nat f) H C L ltac:(lia) ltac:(lia) S0 ltac:(lia)).
Qed.

(** the same inside the struct: closed piece bounds, the struct's own range *)
Lemma jk_u64A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (A_diStmt.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 8 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u64 (bor b) f 0 mod 2^64 = v mod 2^64 -> MemRel.cell psegs m (S + f) 8 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u64A; eauto. lia. Qed.

Lemma jk_u32A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (A_diStmt.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 4 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u32 (bor b) f 0 mod 2^32 = v mod 2^32 -> MemRel.cell psegs m (S + f) 4 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u32A; eauto. lia. Qed.

Lemma jk_u16A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (A_diStmt.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 2 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u16 (bor b) f 0 mod 2^16 = v mod 2^16 -> MemRel.cell psegs m (S + f) 2 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u16A; eauto. lia. Qed.

Lemma jk_u8A : forall (m : mem) S cs (o n : nat) b f v,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (A_diStmt.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= f -> f + 1 <= Z.of_nat o + Z.of_nat n -> Z.of_nat o + Z.of_nat n <= 5968 -> 0 <= S -> S + 5968 <= 2^64 ->
  init_u8 (bor b) f 0 mod 2^8 = v mod 2^8 -> MemRel.cell psegs m (S + f) 1 v.
Proof. intros m S cs o n b f v H C L F1 F2 F3 S0 SH E. eapply jg_u8A; eauto. lia. Qed.

(** closed numeric side goals (nat literals of 5000 or more are Nat.of_num_uint terms: no lia) *)
Ltac zc := first [ (vm_compute; congruence) | lia ].
Ltac modeq := first [ reflexivity | (f_equal; lia) | (f_equal; f_equal; lia) | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.swrap32_mod
                    | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.swrap64_mod | (vm_compute; reflexivity) ].
Ltac lenb HL := rewrite HL; apply Nat.leb_le; reflexivity.

Ltac jp HC HL o n :=
  first
    [ eapply (jk_u64A _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
    | eapply (jk_u32A _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
    | eapply (jk_u16A _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
    | eapply (jk_u8A _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq] ].

(** one field of the struct deflateInit2_ hands over: a stored cell of adi_ok, or a read inside one of its grant pieces *)
Ltac fld HC HL :=
  first
    [ eapply st_C8A; [exact HC | reflexivity | zc | modeq]
    | eapply st_C4A; [exact HC | reflexivity | zc | modeq]
    | eapply st_C1A; [exact HC | reflexivity | zc | modeq]
    | jp HC HL 32%nat 16%nat | jp HC HL 64%nat 8%nat | jp HC HL 73%nat 7%nat | jp HC HL 104%nat 8%nat
    | jp HC HL 128%nat 4%nat | jp HC HL 148%nat 48%nat | jp HC HL 204%nat 2804%nat | jp HC HL 3008%nat 2880%nat
    | jp HC HL 5900%nat 4%nat | jp HC HL 5908%nat 44%nat | jp HC HL 5960%nat 8%nat ].
(* zlib 1.4 (                 ): the run at 5908 is 44 bytes (bi_used at 5944 is inside it; high_water is stored at
   5952), and the 60th scalar, slid, is read in the grant piece at 5960 (U's ZdInitRepU.fld word for word) *)

(**               (for         ; l.203 was one 27 s sentence): the grant piece holding a field offset, computed once, and
    the field's width, pick the one lemma (fld searched every stored form and every piece x width, each failure running a
    cell_at reflexivity over the unary offsets); (0, 0) = a stored cell. fld stays as the fallback; the 60 fields go in
    sentences of 5 (each under 1 s) *)
Definition piece_ofA (f : Z) : nat * nat :=
  if (32 <=? f) && (f <? 48) then (32%nat, 16%nat)
  else if (64 <=? f) && (f <? 72) then (64%nat, 8%nat)
  else if (73 <=? f) && (f <? 80) then (73%nat, 7%nat)
  else if (104 <=? f) && (f <? 112) then (104%nat, 8%nat)
  else if (128 <=? f) && (f <? 132) then (128%nat, 4%nat)
  else if (148 <=? f) && (f <? 196) then (148%nat, 48%nat)
  else if (204 <=? f) && (f <? 3008) then (204%nat, 2804%nat)
  else if (3008 <=? f) && (f <? 5888) then (3008%nat, 2880%nat)
  else if (5900 <=? f) && (f <? 5904) then (5900%nat, 4%nat)
  else if (5908 <=? f) && (f <? 5952) then (5908%nat, 44%nat)
  else if (5960 <=? f) && (f <? 5968) then (5960%nat, 8%nat)
  else (0%nat, 0%nat).

(* the width is a nat: matched as its Z value *)
Ltac fldA HC HL :=
  lazymatch goal with
  | |- MemRel.cell _ _ (_ + ?f) ?w _ =>
      let p := eval vm_compute in (piece_ofA f) in
      let wz := eval vm_compute in (Z.of_nat w) in
      lazymatch p with
      | (0%nat, 0%nat) =>
          lazymatch wz with
          | 8 => eapply st_C8A; [exact HC | reflexivity | zc | modeq]
          | 4 => eapply st_C4A; [exact HC | reflexivity | zc | modeq]
          | 1 => eapply st_C1A; [exact HC | reflexivity | zc | modeq]
          end
      | (?o, ?n) =>
          lazymatch wz with
          | 8 => eapply (jk_u64A _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
          | 4 => eapply (jk_u32A _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
          | 2 => eapply (jk_u16A _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
          | 1 => eapply (jk_u8A _ _ _ o n); [exact HC | reflexivity | lenb HL | zc | zc | zc | lia | lia | modeq]
          end
      end
  end.

(* ===================================================================== *)
(** ** the scalars *)

Lemma vals_IA : forall body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B S,
  TrInitApi6a.dvals6a (set_gzhead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B) 0)
    (DSP pv W P H B) S
    (init_u64 (bor body) 2904 0, init_u64 (bor body) 2920 0, init_u64 (bor body) 2928 0,
     init_u64 (bor body) 2944 0, init_u64 (bor body) 2952 0, init_u64 (bor body) 2968 0)
  = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.vals_I body pv wr wb9 ml lv st0 W P H B.
Proof. intros. reflexivity. Qed.

Lemma init_scalarsIA : forall (m : mem) S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B,
  rw_cells psegs m S (A_diStmt.adi_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  0 <= S -> S + 5968 <= 2^64 ->
  ZdInitRstA.ds6a_scalarsI m S (DSP pv W P H B)
    (set_gzhead (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B) 0).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitRepA ()) [] "#,B{p%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;S1:Q10Q11Q!sM%;O1S1<O1pB1000g002]S1=g003;S1>Q1<O1S1?Q!s%-g003[S1@Q!s%-g0049Q1=!s%>g005Wg006bS1AfFfEg0082S1BfDf4f9f8f7f6f5f3f2f1f0O;O4g009LS1Cg009fS1Dg00:ES1EQ1<fEO2g00:eg00;Dg00;ag00<?g00<]g00=;g00=YO1!s$,S1FO3g00>7S1Gg00>SS1HfGO2Q!s5$?1S1IfHg00?NS1J!w%2?lS1K!s4$!s++K!s2'!wA&LO1S1MO1S1NO1S1O!s<%P!tQ1Q!u,$@QS1RQ!t3&!se&S!s6$!wr$TO2S1U!sP%ng00AHS1VQ!s%0=Q1=O2S1W!s-&X!s-&Y!s-&Z!s-&[Q1[g00AhS1\g00C2S1]fKfJg00DMS1^g00E]S1_g00G<S1`g00H]S1afIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f5OAQ1H!tr$J2S1b!x0,O5fJf0O4O5i201dpB0120g00KAS1cQ!th$Q1cQ!ty$!s/$X!s/'W!s/'!yF&KaS1dg00M:S1efHO1Q!w^0KQ!wY0!wA$fO1S1gO1S1h!w?1iQ1HO3S1jQ1dQ!st:!s+%!sd$kO1S1l!sg/m!sg&nO4!si;!sf%!sa$o!sa/p!sa&q!sa@!s%%OO1S1rO1S1sO1S1t!sj'uO1S1v!so&w!so=KQ!s_%x!s_'yO1S1z!s_&{!s_@KQ!tH%|!s`%}!s,%~O1S20!sg%21O4S22g00NNS23Q1>Q1=O1g00NlfHf8!y5+9!~+&4O;S24!sN'Q1\Q!z>%Q1^f0O5i211l!y8$1g00PBS25g00P]S26Q1AfJQ1IfI!y~'QeS27Q!s%7g00RDS28!u#$29!s,%:!ux&2;O1S2<f8O5g00RcS2=Q!t,1J!#5b$2>O2Q2:!v5'!y#%LO1S2?O1S2@O1S2AO1S2BO5S2CQ!sn76O1S2DO2Q2<f4O5S2E!sM8!w</!~^%2FO1S2GO1S2HO1S2I!sj$g00S>S2Jg00S[S2K!sc$3O1Q1If;Q1JQ2FO1O2O2S2L!sB$4O1S2MO2S2NO5S2O!tL87O1S2P!t/$Q1If4g00T;S2Q!y1-2P!x_&Rf4!t-%SO5S2T!uD=!vC%UO1S2VO1S2W!t-&!sy,W!sy&XO5S2Y!sp:!ut%ZO1S2[!wU$f=O5S2\!veD!vh,]!xg'^O1S2_!tV&HO5S2`!sm5T!tv31T!tv&aO5S2b!tGD!w9$c!tB'dO1S2eO2!zW$8!|%$TXS2fg00UnS2gO1O5S2h!s|>KQ!st,iO1S2j!u~$g00WIS2kg00XaS2l!vu+j!t}&mO1S2nO5S2o!vz;!w_$pO1S2q!{Q%!yh,f<O2S2rO5S2s!se;!{c$tO1S2u!wa%<O5S2v!uB>f!u=%wO1S2x!tA&QQ2r!tD'O2S2yO5S2z!tB;!xx${O1S2|!|d%7O5S2}!w\C!{~$!vc&~O1S30!xU33!#5%%31O5S32!tN;^!sj$33!tK%6O5S34!tKD!z@&!sa%5!sa%5O5S36!sa;8O1S37O1S38!vE&!xO+38!tw&9O5S3:!yP@16!tF,;!xQ3Q!#3;']O1S3<O2S3=O2S3>O5S3?!{OD5O1S3@!t/,A!t/%3=O5S3B!tf@!s]/C!xv+3>!xv-3DO5S3!#6,:2d!sc%F!{r'Z:S3GQ2QQ1IQ3=!sL$!~`+3HO2!t$/IQ3HO2S3JO5S3K!t0;i!sb%LO!#6w%ZW!yD/L!wK&MO1S3NO5S3O!so;p!so%P!x74!#6R%3QO5S3R!~aAU!sk%S!s,%T!sr4!#4S%3UO5S3V!tY;t!se%W!se&k!sh/!#75%3XO1S3YO5S3Z!taA!x2-[!t^4[!st&\O5S3]!t^;w!se%^!se4^!se&_O5S3`!tV;h!se%a!se4a!se&bO5S3c!se8sO1S3d!s`4d!s`&eO5S3f!|kAN!uw,g!so4g!so&hO5S3i!uw;{!se%j!se4!#7l%3kO5S3l!wOAH!tV,m!so$f:O5S3n!}xC2GO1S3!#Eq'S3p!sd%9O5S3q!}wA!s\-r!u34r!u3&sO5S3t!ur;~!se%u!zK7u!sh&vO1S3wO5S3x!sm5i!}Q$Q1jO5S3y!udA2Q!#I5/3z!tD7!#G=%3{O1S3|O5S3!#9O5m!tD&nO5S3~!sF5p!sF&qO5S40!wJC!#J8/41!td641!td%42O1S43O5S4!#9h5v!tD&wO5S45!sF5z!sF&{O5S46!vJD|O1S47!te'8O1S49!tj79!tj&:O1S4;O5S4<!t&42!#<Z%21O5S4=!|bA!#CC&!#5@%4>!v=/?!tQ7?!tQ&@O1S4AO5S4B!w;C!s|1C!s|7C!s|&DO1S4EO5S4F!s|;u!sm%GO!#Gg'Q2LO2S4HO5S4I!xpDtO1S4J!t^,K!t^&LO5S4L!vM@!s]/M!}=34M!u:&NO5S4!#:=:1y!se%!#:=&JQ2QQ!#J\%3O1O2!#;s$4QO5S4R!uCDx!vx/SO!#BC14S!ta&TO5S4U!st:4!#Nw$4V!se4V!se&WO5S4X!xUD7O1S4!#[;'S4Z!vA4Z!sw&[O5S4\!w2A!so-]!so4]!so&^O5S4_!so;!#5I$4`O2Q29g00[o!sg+`!sg&aO5S4b!|3A}!tX,c!z{7c!sr&dO1S4eO5S4f!~PD2Q1PO1S4g!x//hO!#MC+4i!w6D!sb0!#:r34!#:r%4kO5S4lg00]HS4mO2S4nO2S4oO2S4pO2S4qO2S4rO2S4sO2S4tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4zO2S4{O2S4|O2S4}O2S4~O2S50O2S51O2S52O2S53O2S54O2S55O2S56O2S57O2S58O2S59O2S5:O2S5;O2S5<O2S5=O2S5>O2S5?O2S5@O2S5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5TO2S5UO2S5VO2S5WO2S5XO2g00]dS5YfJfIQ1B!#YQ;5ZQ1Hf8f8f3g00_@S5[Q1:g00_ZS5\O1g00`dS5]Q5\g00aFS5^g00bPS5_Q19f8O2!#V=$Q1Cg00c6S5`g00c\S5ag00dBS5bO3S5cf0Q5cg00dhS5dQ5`Q5a!s+$`p-0f0Q4mg00eDS5eQ5ei221cn0112200030!s#$i231epB0123g00eaS5fQ5bf0O6Q5eg00f=Q5ef!x0$gi242H0pB2124i253Heq!s3$5i261x!sk$6S5hQ1GQ1HQ1HO2dQ5[!#ai$f\S5if8Q1UO2O2O:Q25Q2CQ5Xg00g<S5j!vp$5ZQ2>Q2BQ2Bf3!sb$:Q5\O1Q!vH'hXS5kQ!vC$Q2B!vD-Q!v?$ibS5lQ!v:%mf0Q5mQ!v5&l!v5/5eQ4mQ5e!v'3!u~%Q!uy/Q5g!ug%!u`%!u['n!u[&2>!u[+Q5iQ2BQ1RQ1SQ2!yj$o!ub-EQ5WQ!yO&5ZQ2Df4f4!u[6Q5^!uV%f4!uU+!t=,D!t=/f4!vm1OQ5V!t1/IQ2NQ2N!t3?Q2N!t46I!uK1N!t51TQ5Ug00jHS5p!t:+7!s%j<!#4h+!#4n%5q!s93!sI5rQ5qfHQ2PQ2S!yO9keS5sQ5qg00loS5tfHQ!s\$O3!uP$2S5uQ23Q1DQ1FQ1Dg00nES5vg00n_S5w!sS&2S5xf0O2i271n!xz$7!sY$DQ2=!}a%o6S5yg00oVS5zf1f0O2g0106S5{O3Q5vf2f1O2!#r3$S5|Q5v!sK%!{%$yQ5z!sG%Q5{O3S5}!sO%Q5}Q5vf3f2!sa'g010V!s`%f1n2001!{$%120!~6'81m!tp$8!tv%S5~!ty&5|pB1!s>$1127S6!{x$xQ1FQ5[!tR${O2S61O3!{_%Q!#r6$HO2S62f2O6S63Q!~D$g0119S64Q5rO1S65!{\$d!y^'I!wU$>O2Q1IQ65Q64Q!x9$2S66!sM,66Q1QO2dS67g011YQ1CQ1DQ62Q1FO3!s4$=Q64Q62O1S68Q64Q1FO1S69O3S6:g012@!uN$=!s`%O1!sI$C!#iM%D!x:$12e!sp+f1!sI$f0O1!t-&D!vf$3g013B!vq%O3i291y!vW$9!~Q%Q62Q68!{{&68O2Q1FQ69!s7'9O2O<f2O4S6;Q!te$3eS6<!tz&=!|g&69O2S6>Q6<!vs&JO2S6?O1S6@!sI'4Q6?!vD%Ag014JQ1SQ1TO2S6Bg0152S6CQ1HQ1SO2!#6g&TO2Q!s<&U!y7'!yx&6D!sK'SO2S6EQ4mg015N!s|%f!xS$!yE%:2Ha!ua$:S6FQ!sP$!sa'!s{/!sF$GQ1=g0162S6Hg016RS6IO1Q1>Q6IO1g017>S6JQ1=f!u?$Kg017\S6L!#nR%18:S6Mg018^S6N!s;'9IS6Og019hS6PQ6Pg01:HS6Qg01:hS6RQ!sQ&Q6OQ!sG$Q!sB$;LS6S!t^%<7S6T!xx$H!}+$<ZS6Ug01=AS6!#wA$3O2S6WO4g01=dS6XO7S6Yg01>DS6ZQ6PO1Q6YO8g01>f!t>,QO2S6[g01?Hf0f2Q61!}d%g01@:f0f2!}f&dg01@f!tO%f1O3O4S6\i2;4__ff!|[$;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!wQ$>!sr$GQ1H!#3%$!s0$1!wT0>f0fOf7O2i2?7__arith!sp$?i2@7__sat1!#=I$@i2A!s7&1!s7$Ai2B5cstr!sF%Bi2C4cstr!s4$Ci2D3HL!sA%DS6]Q!{?$Q6=Q6>Q6@Q6AQ6BQ6DQ6FQ!y#$Q6HQ!xu/Q6KQ!xa&Q6M!x+7Q!xC9Q!x>'AES6^!t$$WQ!xG&QO2O3Q!xD$Ah!sA$!s>%!{t$9O3O4Q!xD%_Q!x?+_O8Q6[Q6\!wI%!w=%!w4%!w+1If0!t0$!{X$!s8&1!s8,!w<46O2!w1%!v~%!vs%!vj%!vb%!v['`g01BKS6a!t8$!#<C$RO1!s-$SO1Q1UQ1UQ!sE+1=!#8E&i!sQ%Q2S!#3o%!sD-!~@'bQ5iO2S6c!whE!wk5g01B!vf%!}e$2O2f1g01CF!w\$O4!x0,!wq>Q6Wg01CdS6dQ!ww&!|}%!$%{%2S6eg01DKS6!|+$6WQ6eO3!wt+!wdAi2E4__x2!s4$E!u{'CQ1=f0!wh%2Qf0f1O2O2O3!we%!s+$Ef0f:!#Qk%N!#v9+!w{IO!#8:&1UO2O8OAQ25Q2YQ5TQ!#A++!#?^'WQ2Xf3Q5uQ63!#:w&5Q2WO2d!#;q$Q1I!sL$>O2Q!#;E$67Q6]Q6`!#BF,X!#BF&!t;%\Q5SQ!#G?,[f=f=!#CS7!#G8%f=!#CR5[!#D`/=Q!#Ek/`Q5R!#D`-_!#I/$!#D`?1H!t4'S6g!t7-_!#Dc/!#9-%O2S6h!t;&bQ5QQ!#Dau!s%:5r!#D^;6i!s1,j!sL;!sI,kQ2<fHQ1TQ2a!v98sQ2<Q5tfHQ!sR$!#E&&!#E#-Q5vQ5w!sF&2S6lf0O!{9%7Q5~Q60f0Q6lQ1FQ!#BX,!#BN$!yX&64Q6kO1S6mQ1T!yo01T!#BF+mQ64Q2<O1S6nO2S6o!#BI,o!#BI$!z64a!z61hQ5Pg01Dn!wp+eQ2>Q2fQ2gO1!#H,71FJ!y4$;!tW$!zB4e!#Jn0!so%!#W[%3!#cc$!zR,oQ5Og01GTS6!yBG6k!wy7qQ2;fHQ2jQ2n!wy;;!wy&qQ2;!wy?!sF$2S6r!wy7r!wy:n!wy'qO1S6sQ2j!~j1jQ2M!wy&s!wy$;!#6#$t!wv-t!wv/g01I1S6uQ2mO1!wp&sQ5N!#3$-qQ2rQ2r!#3&>Q2r!wg6q!wg1r!#3+0vQ5M!t5/uf<f<!#47?<!t26u!#47/<!t11zQ5L!t1/x!vC$rg01JLS6v!#9>'wQ2y!uU@6w!tI6x!uU1y!tJ1}Q5K!#5[-|f7f7!#TH?7!t26|!uU07!#S9/32Q5J!#5Q~!#5Q-6!#S6C!s$AS6x!#5F$30Q31!#5FBx!#5FAx!#5F%y!|K7y!#5FBxO1S6zQ30!|K030!#5F+zQ!#5>${!|F-{!#5>831!#5>/34Q5I!xf-33f6f6!xf@6!xf533!xf06!xf16Q5H!t1/5f5f5!t1@5!t165!t105!t11:Q5GQ6!yqt6x!y@E!s$1S6|Q2:fHQ38Q39!yN;:!yN&|Q2:!yN?!sF$2S6}!yN7}!yNC|O1S6~Q38!yN18!#6s+~Q64Q2:O1S70O2S71!yV,71!yV:9!#3>&!yV%?Q5F!#4b,3;Q3>Q3>!#4M?3!#;e53;!#4M/3>!#4M/3BQ5E!t5/AQ3=Q3!#D7?Q3!#D853A!t51!#D903EQ5D!t5/C!vP$>Q!#6{+72Q3D!tE@72!tE6C!tE1D!tE1KQ5C!tE/FQ3GQ!$4~'cO1S73O2S74!#uT$75Q3J!tRA!|P7F!x=$!#N=,75O1!t]$JO1Q5oQ5o!#N=;!tA$Q6c!sG,3GQ74O1Q3GQ3IO1Q3HQ3H!sf63G!sQ%Q3IQ5[Q6bQ3GO2!#SO`!#NE?!#S3073!#S3$dQ!#N5%^!sK63<!sK%!s3%H!s3-!#yn'!#NfIQ!#NU&!#SO$73O2!$7m%!s6$3<!#z`%!t#/!#SS'AO1!#NTO!tx$8!s5+!yi$8!yi&OQ5B!#<[i6|!#5ND!s$%S76Q6jfHQ3LQ3!#k98sQ6j!#5T$!sR$!#hH'77!#5W5!sI%2S78!#5W578!#5W7S79!#EO+76O1S7:Q3L!#50+1IQ3L!#<&'7:Q64Q6j!~;%;!#5W,;!#ej%7<!#ER'JjQ3M!#EO&3RQ5A!#9k,!ur+PQ3Qf3Q77Q!tY+7:Q3!#g=03P!#7,$!tA%!t2'!#3%,Q!#6f0VQ5@!t;7TQ3U!t;6T!t;1T!t;BU!t;1ZQ5?!t;7WQ3Y!t;6W!t;1W!t;86uQ3X!vZ+]Q5>!t07[Q3\!t06[!t01[!uEB\!uE1`Q5=!t;7^Q3_!t;6^!t;1^!t;B_!t;1cQ5<!t;7aQ3b!t;6a!t;1a!t;Bb!t;1fQ5;!t;7dQ3e!t;6d!t;1d!t;Be!t;1iQ5:!t;7gQ3h!t;6g!t;1g!t;Bh!t;1lQ59!t;7jQ3k!t;6!#Pg03j!t;Bk!t;1nQ58!#<n-mf:f:!#OB?:!#<N5mO!#=z,f:!#=y0qQ57!t1/pf9f9!t1@9!t16p!t109!t11tQ56!#G'u!s%~!s%$76!#9OD!s$qS7=Q!twV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%L7=!$$-D!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$IS7>fHQ3rQ3s!$v097>!$v0%=Q7>!$v0+?!$v06!sI$2S7@!$v06@!$v09A!%+d+7=O1S7BQ3r!$l,0r!%+d'7B!sN$>!$v0$C!sM,7C!$v0&D!$k73s!$k70xQ55!$lL-=Q!u{%uQ3wf3Q7?Q7A!s|'BQ3u!tZ1u!$lL%!tJ$!t;+6uQ3v!$sg'yQ54!${F,!t0'1iQ1j!t051i!t001i!$xn$!t02!uE+1j!%5[0}Q53!uE7zQ3|!uE6z!uE1z!uE<{!uE+~Q52!uE7mQ1n!uE6m!uE1m!uEBn!uE040Q51!t;7pQ1q!t;6p!t;1p!t;Bq!t;14Q50!vZ641Q43!t;541!t;041!vZ;42!vZ'45Q4~!uE7vQ1!z'61v!uE1v!uEBw!uE16Q4}!t;7zQ1{!t;6!xy11z!t;B{!t;1<Q4|!vZ79Q4;!vZ69!vZ19!vZ<:!vZ+=Q4{!uE620Q21!t0520!t0020!uEA2!%?204BQ4z!$to~!$toy!s%~!s%~!s%~!s%~!s%s7>!#=7D!s$~!s$>S7E!sKE!s$~!s$~!s$KS7FQ7EfHQ4?Q4A!#AS:E!#AS%FQ7E!#AS+G!#AS6!sI$2S7H!#AS6H!#AS9I!#5#%64Q7FO1S7JQ4?!#6H0?!#AS+J!sN$E!#AS$K!sM,7K!#AS&L!#6g,@!#6g'FQ4y!#7q-!up'CQ4Ef3Q7GQ!tW+7JQ4C!tO1C!#7q%!t?$!t00D!t0+IQ4x!%M],4GQ4HQ4!%c,@4H!%,[44GO!%,[,Q4H!%Ma/4LQ4w!%-g,4KQ2LQ2L!%EE?2L!t56K!t502L!%-k/4OQ4v!#8z~!#8z~!#8z~!#8z~!#8z~!#8z~!#8zi!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%v7F!$8AD!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$oS7M!'Al$4MQ4N!'AlA!sR$!'Al=!sF%2S7N!$y\6N!'AlA7MO1S7OQ4MO2!'#x,4M!$yY+OQ!'Ad$!'2/,7P!'Ad84N!%;~/4RQ4u!$wC-PQ4QQ4Q!$wC?4Q!$wC5P!$xR0Q!$wC0UQ4t!'8KE7M!wO5QQ6ifHQ4SQ4T!'7g:i!wO&QQ6i!$~0+R!wR7!sI$2S7S!wR7S!$~09T!$~0,QO1S7UQ4S!$|_0S!'7g+UQ64Q6i!$~0$V!wZ-V!$~0&W!w]4T!%4g0XQ4s!%5|-!u{'VQ4Wf3Q7RQ!tb+7UQ4V!tZ1V!%5|%!s=$!t;6W!t;1\Q4r!%#P-!t;'ZQ4[!t;6Z!t;1Z!%#P%!t;;[!z/1_Q4q!t;7]Q4^!t;6]!t;1]!t;B^!t;1bQ4pg01LE!t=4`Q4a!t=6`!t=1`!'o%$!t=<a!+,-&D!z2%!tE&fQ4o!uZ7cQ4e!tC6c!tC1c!uZ86uQ4d!%'A'iQ4n!%'A-hQ!'gH&!'f{-4h!~`$!'fh%4lQ4m!%%X~!%%Xm7QO1!s$~!s$-S7X!'YN$4jQ4k!#88:!'YN%!sR$!#88>!sF$2S7Y!#3d6Y!#88BXO1S7ZQ4j!y#1!'bs+7Z!'YN$7!'?e$!s_$7[!#889!'9I,5fO4!s$~!s$>Q1\Q1AfJfIg01MbS7\!+vN&DO2S7]!+t-&DQ1HQ2<O4Q7\Q!s=/2>Q2:!s=6D!sT9I!s=9P!s=9W!s=9[!tA9_!sT81T!sk9e!{1$8O1!sB6j!t/9q!s=9u!s=9x!s=9|!t]830!s=93!s=95!s=98!tA83;!s=9A!s=9C!s=9F!s=9L!tX9P!sT9T!s=9W!s=9!xV93^!s=9a!s=9d!s=9g!s=9!xh93m!s=9p!s=9r!s=9!y>91i!v`9z!sT9m!{K9p!s=841!sk9v!sk9z!sk99!sk82!zp94?!sT84!yl94G!sk9K!sT9M!s=9!z'94S!t&9V!s=9Z!sk9]!s=9`Q29!s=6c!sT9h!tA9!z'&6HQ7]O1O3!s$~!s$>Q7\Q1=f8!s-%Q2B!s7&4!s7'N!s/'S!s/'X!sI&=!s7&1H!s@'a!s/'!'zL%!s4&n!s/'r!s`&<!s7'y!s7&7!s7&3!sZ&f6!s-&5!s?'9!s/'>!s/'!tM'3D!s/'J!s/'!u&'3Q!s/'U!s/'Y!s/'\!s/'_!s/'b!s/'e!s/'h!s/'k!t]&:!s-&!t\+s!s/'w!s/&1j!s8'|!s8'!uu'1q!s/&4!w<&Q1!s\+{!sA';!s/&2!v\'4A!s/'E!s/'!w6+L!s8'!ug'4!ug'4T!s/'W!s/'[!s/'^!s/'!wu'4!ug'!x8+4kQ6H!+4=$3!s$~!s$?5e!,/G%JfIQ1^Q24!s9$_Q1`Q1a!,6OA9f4!,6Q%Q1b!,;T'4O5fIQ22O4g01NB!sjD!s^+fIOFO6O4i2F2SHpB012Fi2G2S!+Qt$Gi2H2HL!s2$Hi2I2HC!s2$Ii2J1B!s1$Ji2K1!s`%Ki2L1P!s1$Li2M1W!s1$Mi2N2pv!s2$Ni2O3st!t'%Oi2P2l!s?%Pi2Q2m!,2B$Qi2R3wb!+GQ$Ri2S2wr!s2$Si2T2cs!s2$Ti2U2bb!s2$Ui2V2bh!s2$Vi2W2bp!s2$Wi2X2bw!s2$Xi2Y2b!tG%Yi2Z2b!u5%Zi2[2b!u6%[i2\2b!u7%\i2]2b!u8%]i2^4bod!+I9$^i2_1S!s1$_!s+$8o").
Qed.

(* ===================================================================== *)
(** ** the inline arrays *)

Lemma jg_arr16A : forall (m : mem) S cs (o n : nat) b off stride cnt,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (A_diStmt.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= off -> off + stride * (cnt - 1) + 2 <= Z.of_nat o + Z.of_nat n -> 0 <= stride -> 0 <= S ->
  S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  MemRel.cells psegs m (S + off) stride 2 cnt (arr_get (arr_u16_of (bor b) off stride cnt)).
Proof.
  intros m S cs o n b off stride cnt H C L F1 F2 ST S0 SH i Hi. unfold arr_u16_of. rewrite arr_get_init.
  replace (S + off + stride * i) with (S + (off + stride * i)) by lia.
  eapply jg_u16A; [exact H | exact C | exact L | nia | nia | exact S0 | exact SH | reflexivity].
Qed.

Lemma jg_arrs32A : forall (m : mem) S cs (o n : nat) b off stride cnt,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (A_diStmt.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= off -> off + stride * (cnt - 1) + 4 <= Z.of_nat o + Z.of_nat n -> 0 <= stride -> 0 <= S ->
  S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  MemRel.cells psegs m (S + off) stride 4 cnt (arr_get (arr_s32_of (bor b) off stride cnt)).
Proof.
  intros m S cs o n b off stride cnt H C L F1 F2 ST S0 SH i Hi. unfold arr_s32_of. rewrite arr_get_init.
  replace (S + off + stride * i) with (S + (off + stride * i)) by lia.
  eapply jg_u32A; [exact H | exact C | exact L | nia | nia | exact S0 | exact SH | apply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.swrap32_mod].
Qed.

Lemma jg_arr8A : forall (m : mem) S cs (o n : nat) b off stride cnt,
  rw_cells psegs m S cs -> cell_at cs o = Some (CB n (A_diStmt.sl b o n)) -> (o + n <= length b)%nat ->
  Z.of_nat o <= off -> off + stride * (cnt - 1) + 1 <= Z.of_nat o + Z.of_nat n -> 0 <= stride -> 0 <= S ->
  S + Z.of_nat o + Z.of_nat n <= 2^64 ->
  MemRel.cells psegs m (S + off) stride 1 cnt (arr_get (arr_u8_of (bor b) off stride cnt)).
Proof.
  intros m S cs o n b off stride cnt H C L F1 F2 ST S0 SH i Hi. unfold arr_u8_of. rewrite arr_get_init.
  replace (S + off + stride * i) with (S + (off + stride * i)) by lia.
  eapply jg_u8A; [exact H | exact C | exact L | nia | nia | exact S0 | exact SH | reflexivity].
Qed.

Lemma init_arraysA : forall (m : mem) S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B,
  rw_cells psegs m S (A_diStmt.adi_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  0 <= S -> S + 5968 <= 2^64 ->
  DS6a.ds6a_arrays m S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitRepA ()) [] "#%a;p%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;S19Q10Q11Q15!sE%:O1pB1000g002]S1;g003;S1<Q1:O1S1=Q!s%-g003[S1>Q!s%-g0049Q1;!s%>g005Wg006bS1?fFfEg0082S1@fDf4f9f8f7f6f5f3f2f1f0O;O4g009LS1Ag009fS1Bg00:ES1CQ1:fEO2g00:eg00;Dg00;ag00<?g00<]g00=;g00=YO1!s$,S1DO3g00>7S1Eg00>SS1FfGO2Q!s5$?1S1GfHg00?NS1H!v{2?lS1I!s4$!s++I!s2'!w;&JO1S1KO1S1L!t?'M!tN1N!u&$@QQ!t,&!s_&O!s6$!wi$PO2S1Q!sM$PBS1Rg01O_S1SQ1?fJQ1GfIQ!ti,!t^2!st&T!t<'U!s/'VO2!s\$!y+$Wg00QeS1XQ1Xg00RDS1!vD$S1Z!sK$!uU2I!y:&!u=/[g01PhS1\!xD$1R@g00H]fHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f4OAS1]O1O2O7g00RcS1^Q!uQ7IQ!u2,_O2Q1WQ1ZQ1[Q!t@'SfQ!so'S1`Q!sm:!vC/!uI/4!t&'a!uI,b!s/'c!t>,!v'53!u~1d!t_+UL!t_-eQ!uN=!t6+f!t6,!sm,W2!sm-g!uN>!we/!uZ+!z>$hO1S1i!tt/j!s/'k!uQ0aO1S1l!tI+XX!tI-m!u8>!su+n!su,!sm,Z<!sm-o!w`A2Q!|-/S1pO2Q1O!tn'6O1S1q!t#+[`!t#-r!t#D!vE+L!t0,!t6's!u/&X!s%$Z!s;%t!yv/]B!t;-u!wKPh!t>3!t,%v!}9&3O1!tD$YO1!t?/^!uT/wO2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2g01`?S1~fJfIQ1@fHf8!|u-!#6D$4O;S20!u['!s%~!s%~!s%~!s%~!s%~!s%~!s%St!{N7!s$~!s$~!s$~!s$~!s$3S21!x4U!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%N2!$$-E!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$IS22fHQ1VQ1WQ1[f3g00_@S23Q19g00_ZS24O1g00`dS25Q24g00keS26Q22g00loS27fHQ21Q22O3O2O2O2S28g00NNS29Q1BQ1DQ1Bg00nES2:g00n_S2;!sX&2S2<f0O2i201npB0120!sY$BQ1^Q1Ag00o6S2=g00oVS2>f1f0O2g0106S2?O3Q2:f2f1O2!%%J$S2@Q2:!sK%Q1AQ2=Q2>!sG%Q2?O3S2A!sO%Q2AQ2:f3f2!sa'g010V!s`%f1n20010!s#$12!s-%0i211m!tp$1!tv%S2!tv%BQ2@pB1!s>$1!s>$Cf0Q2<Q1DQ23!tR$?O2S2DO3i222H0pB2122Q!%%S$HO2S2Ef2O6S2F!uh%c6S2Gg00ibS2Hg00dBS2IO3S2Jf0Q2Jg00dhS2KQ2GQ2H!s+$Gp-0f0g00eDS2Lg00]HS2MQ2Li231cn011230003!u@'41e!u:$4g00eaS2NQ2If0O6Q!sc$f=Q2Lf0O2S2O!tz%i253Heq!s3$5i261x!se$6S2PQ1Eg0119S2QQ2!ye$RQ1VO2dQ!sB$Q1G!s%$Vg00S>S2SQ1Wg00T;S2TQ1[!$vh&O2S2UO2S2VO2Q1OO2Q1GQ2RQ2QQ22!sE%W!sz-FQ1WO2dS2Xg011YQ1A!wM$EQ1DO3!s4$;!sa$EO1S2YQ2QQ1DO1S2ZO3S2[g012@!x%$;!s`%O1!sI$AQ1;O1!xB%g012e!sp+f1!sI$f0O1!t-&B!yA$3g013!s1%2O3i271y!v7$7!v=%Q2EQ2YQ23!sl$YO2!y%$Z!s7'ZO2O<f2O4S2\Q!te$3eS2]!tz&^!u`&2ZO2S2_Q2]!yH&JO2S2`O1S2a!sI'QQ2`!vD%bg014JQ1OQ1PO2S2cg0152S2d!vS$!vw$!v^%PO2Q!s<&Q!{j'!|S'e!sK'OO2S2fQ2Mg015N!s|%f1O3pB!y^%82Ha!ua$8S2gQ!sP$!sa'!s{/!sF$h!$|-$62S2ig016RS2jO1Q1<Q2jO1g017>Q1;f!u<$kg017\S2l!wX$g018:S2mg018^S2n!s;'9IS2og019hS2pQ2pg01:HS2qg01:hS2rQ!sQ&Q2oQ!sG$Q!sB$;LS2s!t[%<7S2t!xu$FO2g01<ZS2ug01=!xf$13O2S2vO4g01=dS2wO7S2xg01>DS2yQ2pO1Q2xO8g01>f!t;,qO2S2zg01?Hf0f2Q2D!#49$g01@:f0f2!#4;%dg01@f!tL%f1O3O4S2{i294__ff!|y$9i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!#4@$<!sr$EQ1F!#5V$!s0$1!wN0<f0fOf7O2i2=7__arith!sp$=i2>7__sat1!#4N$>i2?!s7&1!s7$?i2@5cstr!sF%@i2A4cstr!s4$Ai2B3HL!sA%BS2|Q!{9$Q2^Q2_Q2aQ2bQ2cQ2eQ2gQ!xy$Q2iQ!xo/Q2kQ!x^&Q2m!x%7Q!x@9Q!x;'AES2}!t$$vQ!xD&NO2O3Q!xA$A!tC%!s>%!{n$8O3S2~O4Q!xG$30Q!xB+!t6>Q!t1&!t72!%,@12Q!%7B&!#<R%31!tX%!sT5!%,t-i!#=2332!u8&Q!tx+O8Q2zQ2{!y8%!y+%!x{%!xs1Gf0!uw$!}A$S33!#73'f1Q31O2Q32!sC&!y646O2S34!y-%!x{%!xp%!xg%!x_%!xX&35OAQ1RQ1`Q1}Q!%-g%20!#=t$fHQ1_!#?>&Q28Q2F!#7h%2RQ1_!#8s3_Q!#8N+!#8>%XQ2|Q!t3+eQ1|!t37c!t3$d!t36c!t34cQ2SQ1WQ2TQ1d!#9v+O2S36!tK@gQ1{!tK7f!tK<f!tK4fQ!t3BmQ1z!t37k!t3$l!t36k!t34k!uX-l!uX17!tK@oQ1y!tK7n!tK<n!tK4nQ!t3BrQ1x!t37pQ1OQ1q!t36pO2dQ1AQ2Gg00c\S38Q2IO3S39f0Q39Q!#AA$38!#AA,Q2MQ2LQ2L!#A22!#A,$Q!#A$-Q!#@t&!s+$5!#@h%3:!uK-p!vp$O!vp$q!vp/!u`2PQ2fd!ud0uQ1wg01a^!uf'!$'zU!s%~!s%~!s%~!s%~!s%~!s%~!s%222!#9?2!s$~!s$PS3;!sKE!s$~!s$~!s$KS3<Q3;fHQ1s!#;a+3Q19Q24O1Q25Q24Q26Q3;Q27fHQ!sU$!#S`'3=Q!#S[,Q2:Q2;!sI&2S3>f0O2!#SL%2BQ2Cf0Q3>Q1DQ2DO3!#5<$Q!#P|%3?Q!#5:$2QQ3<O1S3@Q1s!#7v3s!#=&%W!#NR$3@!sV$;O1O2S3A!#8-+!#Cvu!#Bq`s!#BP7!%JR12Q1K!wi7B!#BUW!#BC01sO2Q3B!#BC5Q!#B;JCOAg01c>!#93&!yQ+v!%K%+[f3Q3=Q3?!w~&3@Q1v!x54vQ2S!sZ+2U!#:X$!#:f&Q!x7&!#Sc'!s?'!#:j$COAO4!s$1g01d\!%K[$]O3ei2C2SH!v#$Ci2D2S!#<V$Di2E2HL!s2$Ei2F2HC!s2$Fi2G1B!s1$Gi2H1!s`%Hi2I1P!s1$Ii2J1W!s1$Ji2K2pv!s2$Ki2L3st!t'%Li2M2l!s?%Mi2N2ml!s2$Ni2O3wb9!s3$Oi2P2wr!s2$Pi2Q2cs!s2$Qi2R2bb!s2$Ri2S2bh!s2$Si2T2bp!s2$Ti2U2bw!s2$Ui2V2b!tG%Vi2W2b!u5%Wi2X2b!u6%Xi2Y2b!u7%Yi2Z2b!u8%Zi2[4bod!#Uq$[i2\1S!s1$\!s+$1o").
Qed.

(* ===================================================================== *)
(** ** window / prev / head / pending_buf from their grants' bytes *)

Lemma whole_slA : forall (m : mem) A b (k : nat), rw_cells psegs m A [CB k b] -> length b = k ->
  rw_cells psegs m A [CB k (A_diStmt.sl b 0 k)].
Proof.
  intros m A b k H L. unfold A_diStmt.sl. change (skipn 0 b) with b.
  replace (firstn k b) with b; [exact H|]. symmetry. apply firstn_all2. rewrite L. apply le_n.
Qed.

Lemma blk_bytes_cellsA : forall (m : mem) A b (k : nat) n,
  rw_cells psegs m A [CB k b] -> length b = k -> Z.of_nat k = n -> 0 <= A -> A + n <= 2^64 ->
  MemRel.cells psegs m A 1 1 (arr_len (blk_bytes (bor b) n)) (arr_get (blk_bytes (bor b) n)).
Proof.
  intros m A b k n H L E A0 AH. unfold blk_bytes. rewrite arr_len_init. intros i Hi. rewrite arr_get_init. cbv beta.
  pose proof (whole_slA m A b k H L) as H'. rewrite Z.mul_1_l.
  eapply (jg_u8A m A _ 0 k b); [exact H' | reflexivity | lia | lia | lia | lia | lia |].
  unfold init_u8. rewrite Z.add_0_r, Z.add_0_l. reflexivity.
Qed.

Lemma blk_ush_cellsA : forall (m : mem) A b (k : nat) n,
  rw_cells psegs m A [CB k b] -> length b = k -> Z.of_nat k = 2 * n -> 0 <= A -> A + 2 * n <= 2^64 ->
  MemRel.cells psegs m A 2 2 (arr_len (blk_ush (bor b) n)) (arr_get (blk_ush (bor b) n)).
Proof.
  intros m A b k n H L E A0 AH. unfold blk_ush. rewrite arr_len_init. intros i Hi. rewrite arr_get_init. cbv beta.
  pose proof (whole_slA m A b k H L) as H'.
  eapply (jg_u16A m A _ 0 k b); [exact H' | reflexivity | lia | lia | lia | lia | lia |].
  f_equal. unfold init_u16. replace (2 * i + 2 * 0) with (0 + 2 * i) by lia. reflexivity.
Qed.

(* ===================================================================== *)
(** ** the fresh z_stream with its state stored *)

Local Ltac at_addr X := match type of X with rw_cells _ _ ?a _ => match goal with |- rw_cells _ _ ?g _ =>
                    replace g with a by lia; exact X end end.

Lemma unglueA : forall (m : mem) A c cs, rw_cells psegs m A (c :: cs) ->
  rw_cells psegs m A [c] /\ rw_cells psegs m (A + Z.of_nat (csize c)) cs.
Proof.
  intros m A c cs H. change (c :: cs) with ([c] ++ cs) in H. apply (proj1 (rw_cells_app psegs m A [c] cs)) in H.
  cbn [cells_size] in H. rewrite Nat.add_0_r in H. exact H.
Qed.

Lemma init_zsrepA : forall (m : mem) za zf pv S,
  rw_cells psegs m pv [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells psegs m (pv + 48) (A_diStmt.adi_strm 0 S za zf 0) ->
  rw_cells psegs m (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)] ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 ->
  ZRepA.zsrepA ZdRepA.zmsg_defA za zf m pv S zstrm0 /\ wr_at psegs m pv 112.
Proof.
  intros m za zf pv S H0 H48 H88 P0 P8 PH.
  assert (H0' : rw_cells psegs m pv [C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4);
                                     C8 (Z_to_bv 64 0); C8 (Z_to_bv 64 0); C4 (Z_to_bv 64 0);
                                     CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0)])
    by (eapply Stdio_pure.rw_cells_recast; [exact H0| cbn; repeat split; reflexivity| cbn; reflexivity| cbn; reflexivity]).
  assert (H88' : rw_cells psegs m (pv + 88) [C4 (Z_to_bv 64 0); CB 4 (repeat (Z_to_bv 8 0) 4); C8 (Z_to_bv 64 0);
                                             C8 (Z_to_bv 64 0)])
    by (eapply Stdio_pure.rw_cells_recast; [exact H88| cbn; repeat split; reflexivity| cbn; reflexivity| cbn; reflexivity]).
  pose proof H0 as (_ & W0). pose proof H48 as (_ & W48). pose proof H88 as (_ & W88).
  cbn [cells_size csize A_diStmt.adi_strm Nat.add] in W0, W48, W88.
  apply unglueA in H0'. destruct H0' as [X0 H0']. apply unglueA in H0'. destruct H0' as [X8 H0'].
  apply unglueA in H0'. destruct H0' as [_ H0']. apply unglueA in H0'. destruct H0' as [X16 H0'].
  apply unglueA in H0'. destruct H0' as [X24 H0']. apply unglueA in H0'. destruct H0' as [X32 H0'].
  apply unglueA in H0'. destruct H0' as [_ X40].
  unfold A_diStmt.adi_strm in H48.
  apply unglueA in H48. destruct H48 as [X48 H48]. apply unglueA in H48. destruct H48 as [X56 H48].
  apply unglueA in H48. destruct H48 as [X64 H48]. apply unglueA in H48. destruct H48 as [X72 X80].
  apply unglueA in H88'. destruct H88' as [X88 H88']. apply unglueA in H88'. destruct H88' as [_ H88'].
  apply unglueA in H88'. destruct H88' as [X96 X104].
  cbn [csize Z.of_nat Pos.of_succ_nat Pos.succ] in *.
  split.
  - unfold ZRepA.zsrepA. cbn [zs_total_in zs_total_out zs_adler zs_data_type zs_msg zstrm0].
    split; [at_addr X56|]. split; [at_addr X64|]. split; [at_addr X72|]. split; [at_addr X80|].
    split; [at_addr X16|]. split; [at_addr X40|]. split; [at_addr X88|]. split; [at_addr X96|].
    split; [exists 0; split; [left; split; reflexivity | at_addr X48]|].
    split; [exists (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0), (Z_to_bv 64 0);
            split; [at_addr X0|]; split; [at_addr X8|]; split; [at_addr X24|]; split; [at_addr X32| at_addr X104]|].
    repeat split; lia.
  - change 112 with (48 + (40 + 24)).
    apply (proj2 (Stdio_pure.wr_at_app psegs m pv 48 (40 + 24) ltac:(lia) ltac:(lia))). split; [exact W0|].
    apply (proj2 (Stdio_pure.wr_at_app psegs m (pv + 48) 40 24 ltac:(lia) ltac:(lia))). split; [exact W48|].
    replace (pv + 48 + 40) with (pv + 88) by lia. exact W88.
Qed.

(* ===================================================================== *)
(** ** the twin's model facts, and srep_defA_atI0 (U's init_srepI0) *)

Lemma init_srepI0A : forall (m : mem) (L : N -> option ablk3) (HA : Z -> option Z) za zf hdr S body bW bP bH bB
    (b0 bw bp bh bb : N) cs wr wb9 ml lv st0 pv W P H B (kW kP kH kB : nat),
  rw_cells psegs m pv [CB 48 (repeat (Z_to_bv 8 0) 48)] ->
  rw_cells psegs m (pv + 48) (A_diStmt.adi_strm 0 S za zf 0) ->
  rw_cells psegs m (pv + 88) [CB 24 (repeat (Z_to_bv 8 0) 24)] ->
  rw_cells psegs m S (A_diStmt.adi_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  rw_cells psegs m W [CB kW bW] -> length bW = kW -> Z.of_nat kW = 2 * Z.shiftl 1 wb9 ->
  rw_cells psegs m P [CB kP bP] -> length bP = kP -> Z.of_nat kP = 2 * Z.shiftl 1 wb9 ->
  rw_cells psegs m H [CB kH bH] -> length bH = kH -> Z.of_nat kH = 2 * Z.shiftl 1 (ml + 7) ->
  rw_cells psegs m B [CB kB bB] -> length bB = kB -> Z.of_nat kB = Z.shiftl 1 (ml + 6) * 4 ->
  0 <= wr <= 2 -> 9 <= wb9 <= 15 -> 1 <= ml <= 9 -> 0 <= lv <= 9 ->
  0 < pv -> pv mod 8 = 0 -> pv + 2^8 <= 2^64 -> 0 < S -> S mod 8 = 0 ->
  let D := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DU.Zd.ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B in
  ZdInitRstA.dsk_placeA D S (DSP pv W P H B) ->
  ZdRepA.dsk_blocksA hdr L D S (DSP pv W P H B) -> ZdRepA.dsk_apartA pv S (DSP pv W P H B) D ->
  ZdRepA.dsk_shA m D S (DSP pv W P H B) ->
  ZdInitRstA.srep_defA_atI0 za zf hdr m L HA pv zstrm0 D S (DSP pv W P H B) 0.
Proof.
  intros m L HA za zf hdr S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B kW kP kH kB HZ0 HZ48 HZ88
    HC HL HW LW EW HP LP EP HH LH EH HB LB EB WR WB ML LV P0 P8 PH S0 S8 D PL BLK APt SH.
  pose proof PL as PL0.
  destruct PL0 as (_ & SIH & S47 & SAM & _ & WIH & W47 & _ & _ & PIH & P47 & _ & _ & HIH & H47 & _ & _ & BIH & B47 & _ & _ & _).
  unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE in S47.
  pose proof (Z.shiftl_nonneg 1 wb9) as SW. pose proof (Z.shiftl_nonneg 1 (ml + 7)) as SHs.
  pose proof (Z.shiftl_nonneg 1 (ml + 6)) as SL.
  assert (SW1 : 0 <= Z.shiftl 1 wb9) by (apply SW; lia).
  assert (SH1 : 0 <= Z.shiftl 1 (ml + 7)) by (apply SHs; lia).
  assert (SL1 : 0 <= Z.shiftl 1 (ml + 6)) by (apply SL; lia).
  clear SW SHs SL.
  destruct (init_zsrepA m za zf pv S HZ0 HZ48 HZ88 P0 P8 PH) as (ZS & WZ).
  change (ds_window D) with (blk_bytes (bor bW) (2 * Z.shiftl 1 wb9)) in W47.
  change (ds_prev D) with (blk_ush (bor bP) (Z.shiftl 1 wb9)) in P47.
  change (ds_head D) with (blk_ush (bor bH) (Z.shiftl 1 (ml + 7))) in H47.
  change (ds_pending_buf D) with (blk_bytes (bor bB) (Z.shiftl 1 (ml + 6) * 4)) in B47.
  unfold blk_bytes, blk_ush in W47, P47, H47, B47. rewrite !arr_len_init in W47, P47, H47, B47.
  cbn [p_window p_prev p_head p_pending_buf] in WIH, W47, PIH, P47, HIH, H47, BIH, B47.
  unfold ZdInitRstA.srep_defA_atI0, ZdRepA.dsk_wrA, ZdInitRstA.dsk_invAI, ZdRepA.dsk_bytesA, ZdInitRstA.dsizesAI,
    DS6a.ds6a_windowA, DS6a.ds6a_prevA, DS6a.ds6a_headA, DS6a.ds6a_pendA.
  change (ds_window D) with (blk_bytes (bor bW) (2 * Z.shiftl 1 wb9)).
  change (ds_prev D) with (blk_ush (bor bP) (Z.shiftl 1 wb9)).
  change (ds_head D) with (blk_ush (bor bH) (Z.shiftl 1 (ml + 7))).
  change (ds_pending_buf D) with (blk_bytes (bor bB) (Z.shiftl 1 (ml + 6) * 4)).
  change Segs6a.s6a_segs with psegs.
  split; [exact ZS|].
  split; [reflexivity|]. split; [exact S0|]. split; [exact S8|]. split; [lia|].
  split; [change (ds_gzhead D) with 0; unfold ZRepA.gzh_addrA; reflexivity|].
  split; [exact (init_scalarsIA m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia))|].
  split; [exact (init_arraysA m S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B HC HL ltac:(lia) ltac:(lia))|].
  split; [unfold tree_lens; repeat split; reflexivity|].
  split.
  { unfold ZdInitRstA.dsk_rangesAI. change (ds_status D) with 42. change (ds_pending D) with (init_u64 (bor body) 40 0).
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
  split; [cbn [p_window]; eapply blk_bytes_cellsA; [exact HW | exact LW | exact EW | lia | lia]|].
  split; [cbn [p_prev]; eapply blk_ush_cellsA; [exact HP | exact LP | exact EP | lia | lia]|].
  split; [cbn [p_head]; eapply blk_ush_cellsA; [exact HH | exact LH | exact EH | lia | lia]|].
  split; [cbn [p_pending_buf]; eapply blk_bytes_cellsA; [exact HB | exact LB | exact EB | lia | lia]|].
  split; [exact BLK|].
  split.
  { cbn [p_window p_prev p_head p_pending_buf p_strm].
    unfold blk_bytes, blk_ush. rewrite !arr_len_init.
    pose proof HC as (_ & WS). change (Z.of_nat (cells_size (A_diStmt.adi_ok body pv wr wb9 ml lv st0 W P H B)))
      with 5968 in WS.
    pose proof HW as (_ & WW). pose proof HP as (_ & WP). pose proof HH as (_ & WH). pose proof HB as (_ & WB').
    cbn [cells_size csize] in WW, WP, WH, WB'. rewrite ?Nat.add_0_r in WW, WP, WH, WB'.
    rewrite EW in WW. rewrite EP in WP. rewrite EH in WH. rewrite EB in WB'.
    unfold ZdRepA.DS_SIZE_A, DS6a.ds6a_SIZE. split; [exact WS|]. split; [exact WW|]. split; [exact WP|].
    split; [exact WH | split; [exact WB' | exact WZ]]. }
  split; [exact APt|].
  split.
  { change (ds_wrap D) with wr. change (ds_level D) with lv. change (ds_high_water D) with 0.
    split; [lia|]. split; [lia|]. split; [exact PL | reflexivity]. }
  exact SH.
Qed.
