(*                     (                   ; C5 DUA group A10,                  ): r2 port of         D17b/DUA/Zd/ZdInitRepA.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows:      speed (                    ): init_scalarsIA's field sweep `all: first [exact I | fld HC HL].` (a87: one sentence, 28.7 s) is 61 single-goal sentences; goal k first tries the one fld alternative that closes it (      a96), then the original `first [exact I | fld HC HL]`; BYTECMP: the deflate functions of api-driver.asan are equal to               ; statements and proofs as 11-15. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel Deflate DeflInitLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import Tac Image ZBridge Walk Arr.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require CellBridge.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Import Startup_kit.   (* rw_cells_app *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Common Require Stdio_pure.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require MemRel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import DSLayout.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.   (* qualified only *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require Import DAImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Segs6a DS6a TrInitApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require ZRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require LibRepA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zi Require ZiInitCellA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Zd Require ZdRepA ZdInitRstA A_diStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DU.Zd Require ZdInitCellU ZdInitRepU.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_ZdInitRepA () := KReplay.lz_vm "##yZI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I!tX=Z!sD/!sf24list!sd@N00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState5cstrm00C9!s~T3Lib4Step8rw_cellsC!tkU4D17b3DUA5DAImg5psegsC<!sn]3Tr22Zd8A_diStmt6adi_ok!w<25Logic2eq!wV>3nat00C!x]<length!sF23Nat;of_num_uintK!sE16!xA%4uint01!sC27Decimal!sD%7!sD@;!sD@8!sD@:!sD@1C56Stdlib6ZArith6BinInt1Z2le!|s>Z!s`>3add!sa@!}1H!t->powK!xP9x01!}$=prod!{bX2E16MemRel6field!zqd3D6A6Segs6a8s6a_!{m$!tfX8DSLayout:dsl_l!s1$!tlg;TrInitApi6a7dvals6aC!#4<q:set_gzheadC;!u%Y2DU2Zd:ZdInitRepU5twinIK!vja7ds_ptrs!}j4!yc31!v1f6ZIface8init_u64!v%a;!v%%CellU3borC!|678eq_ind_r!w=l6vals_I!}L83and01!},`4cell!wR<3nat!#3Z-!sE71I!ti<0!#3o<mul!sC<6shift!sF=3sub!y5m5wrap8!svm:Z_DEFLATED!s{m7swrap32!{|t32!w,=div!u8s64!u8t16!z?84True00!#A9e!}C,A6st_C8A!#;i9q01I!#D,X5Cells!}B$!#HO-!|}2!#G?&1K!t4e1C!#J$?7Z_to_bv!#>1;:comparison!u$>!sL/1!sLH3!#6U76!#6U$!xW85False!tS4!xt/1!s{89!s_$_ind!#48<modulo!y[v4A!x3f2!vqH2!u5q7jk_u6!u6h5!#Kgn2sl!y63Peano2le!#KD33Nat3add!#FP<bool!#:^,5!y-$8!sw$Na!sf%lebK!sfA1!sf?6leb_le!z:=of_natC4!sF&9micromega;ZifyClasses7rew_iff!sMB5mkrel!{m87iff_sym!tW34Znat5Nat2Z7inj!t3$!sI=9is_nonneg!uG<>pow_po!sND2lt!sB<:pow!sf&!wB=list01I!v05:ZM!v;,!t#$!z2$00K!sR56VarMap1t02I!sD?!sb75Tauto8GFormula08!sh6=Ring!t]+7!sQ'0C!su;5eK!#5Y4!ul-uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!sI8!st13Op203!spE!#5D<!ur%1!#<#C2!v{<8B!uI&C!yL@CZ!sT$Checker_sound!sXA=!sX0C!y`<4find!uzE!vEF7C3!#=p$7tactics<f_equal_help!{P@3!sD@!x8J!y&F4!#<?u1!#:/f4!#;qu32A!#Osk;!#I}%_mo!#[N@3!tAr64!tA1!|o$!#^-0!#?Mv16A!#85A!tDs!#St$A!#SZ_5!#fCZ!#MQ:arr_get!#[lr?ds_dyn_ltree_fc!t-~ee_dl!t-{d!u6~!t-,!u6u=ds_bl_!u4z!t+/!u2u;!t+%coun!zVt7ds_heap!s~s8ds_depth!#3:p9jg_arr16A!s~q:!s~%s32!t#r8!t#%8A!#iEf4DS6a;ds6a_arrays".
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation aptrA := OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.aptr.
#[local] Abbreviation ablk3 := (aptrA * Z * Z)%type.
#[local] Abbreviation bor := ZdInitCellU.bor.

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
Ltac modeq := first [ reflexivity | (f_equal; lia) | (f_equal; f_equal; lia) | apply ZdInitRepU.swrap32_mod
                    | apply ZdInitRepU.swrap64_mod | (vm_compute; reflexivity) ].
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

(* ===================================================================== *)
(** ** the scalars *)

Lemma vals_IA : forall body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B S,
  TrInitApi6a.dvals6a (set_gzhead (ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B) 0)
    (DSP pv W P H B) S
    (init_u64 (bor body) 2904 0, init_u64 (bor body) 2920 0, init_u64 (bor body) 2928 0,
     init_u64 (bor body) 2944 0, init_u64 (bor body) 2952 0, init_u64 (bor body) 2968 0)
  = ZdInitRepU.vals_I body pv wr wb9 ml lv st0 W P H B.
Proof. intros. reflexivity. Qed.

Lemma init_scalarsIA : forall (m : mem) S body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 pv W P H B,
  rw_cells psegs m S (A_diStmt.adi_ok body pv wr wb9 ml lv st0 W P H B) -> length body = 5968%nat ->
  0 <= S -> S + 5968 <= 2^64 ->
  ZdInitRstA.ds6a_scalarsI m S (DSP pv W P H B)
    (set_gzhead (ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B) 0).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitRepA ()) [] "#'LWp%1p%2p%3p%4p%5p%6p%7p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16O1S17O1S18O1S19O1g002;S1:Q10Q11Q!sM%;O1S1<O1pB1000g002]S1=g003;S1>Q1<O1S1?Q!s%-g003[S1@Q!s%-g0049Q1=!s%>g005Qg006VS1AfFfEg007^S1BfDf4f9f8f7f6f5f3f2f1f0O;O4g0091S1Cg009KS1Dg009jS1EQ1<fEO2g00:JS1Fg00:iS1Gg00;FS1Hg00;dS1Ig00<BS1Jg00<`S1Kg00=>S1LO1!s$,S1MO3g00=\S1Ng00>8S1OfGO2Q!s5%VS1PfHg00?3S1Q!w>2?QS1R!s4$!s++R!s2'!wV&SO1S1TO1S1UO1S1V!s<%W!tQ1X!uB$@6S1YQ!t3&!se&Z!s6$!x/$[O2S1\!sP%Sg00@mS1]Q!s%0=Q1=O2S1^!s-&_!s-&`!s-&a!s-&bQ1bg00AMS1cg00BQS1dfKfJg00CeS1eg00DoS1fg00FGS1gg00GbS1hfIfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f5OAQ1O!tr$I1S1i!xE,O5fJf0O4O5i201dpB0120g00J:S1jQ!th$Q1jQ!ty$!s/$_!s/'^!s/'!y[&JZS1kg00KmS1lfHO1Q!w^0RQ!wY0!wA$mO1S1nO1S1o!w?1pQ1OO3S1qQ1kQ!st:!s+%!sd$rO1S1s!sg/t!sg&uO4!si;!sf%!sa$v!sa/w!sa&x!sa@!s%%VO1S1yO1S1zO1S1{!sj'|O1S1}!so&~!so=RQ!s_$20!s_&2!s'$2!s_%23!s_@RQ!tH$24!s`%5!s,%6O1S27!sg&8O4S29g00M;S2:Q1>Q1=O1g00MYfHf8!y5+9!~A&4O;S2;!sN'Q1cQ!z>%Q1ef0O5i211l!y8$1g00NiS2<g00ODS2=Q1AfJQ1PfI!y~'PFS2>Q!s%7g00PeS2?!u#%@!s,%A!ux'BO1S2Cf8O5g00QDS2DQ!t,1Q!#5w$2EO2Q2A!v5'!y#%SO1S2FO1S2GO1S2HO1S2IO5S2JQ!sn7!vK$KO2Q2Cf4O5S2L!sM8!w</!~^%2MO1S2NO1S2OO1S2P!sj$g00Q_S2Qg00R<S2R!sc$3O1Q1Pf;Q1QQ2MO1O2O2S2S!sB$4O1S2TO2S2UO5S2V!tL87O1S2W!t/$Q1Pf4g00R\S2X!y1-2W!x_&Yf4!t-%ZO5S2[!uD=!vC%\O1S2]O1S2^!t-&!sy,^!sy&_O5S2`!sp:!ut%aO1S2b!wU$f=O5S2c!veD!vh,d!xg'eO1S2f!tV&OO5S2g!sm5[!tv31[!tv&hO5S2i!tGD!w9$j!tB'kO1S2lO2!zW$?!|%$S9S2mg00TIS2nO1O5S2o!s|>RQ!st,pO1S2q!u~$g00U^S2rg00W0S2s!vu+q!t}&tO1S2uO5S2v!vz;!w_$wO1S2x!{Q%!yh,f<O2S2yO5S2z!se;!{c${O1S2|!wa%<O5S2}!uB>m!u=%~O1S30!tA&XQ2y!tD'O2S31O5S32!tB;aO1S33O1S34!|d%7O5S35!w\C!{~$!vc%36O1S37!xU33!#5%%38O5S39!tN;e!sj%:!tK%6O5S3;!tKD!z@&!sa%<!sa%5O5S3=!sa;8O1S3>O1S3?!vE&!xO+3?!tw&@O5S3A!yP@16!tF,B!xQ3Q!#3;'dO1S3CO2S3DO2S3EO5S3F!{OD5O1S3G!t/,H!t/%3DO5S3I!tf@!s]/J!xv+3E!xv/KO5S3!#6,:2k!sc%M!{r'XCS3NQ2XQ1PQ3D!sL$!~`+3OO2!t$/PQ3OO2S3QO5S3R!t0;p!sb%SO!#6w%X`!yD/S!wK&TO1S3UO5S3V!so;w!so%W!x74!#6R%3XO5S3Y!~aA\!sk%Z!s,%[!sr4!#4S%3\O5S3]!tY;{!se%^!se&r!sh/!#75%3_O1S3`O5S3a!taA!x2-b!t^4b!st&cO5S3d!t^;~!se%e!se4e!se&fO5S3g!tV;o!se%h!se4h!se&iO5S3j!se8zO1S3k!s`4k!s`&lO5S3m!|kAU!uw,n!so4n!so&oO5S3p!so:3!z_&q!se4!#7l%3rO5S3s!wOAO!tV,t!so$f:O5S3u!}xC2NO1S3!#Eq'S3w!sd%9O5S3x!}wA!s\-y!u34y!u3&zO5S3{!ur;6!se%|!zK7|!sh&}O1S3~O5S40!sm5p!}Q$Q1qO5S41!udA2Q!#I5/42!tD64!#G=%43O1S44O5S4!#9O5t!tD&uO5S46!sF5w!sF&xO5S47!wJC!#J8/48!td78!td&9O1S4:O5S4!#9h5}!tD&!vJ$<!sF42!uf$CQ23O5S4=!vJC24O1S4>!te'?O1S4@!tj7@!tj&AO1S4BO5S4C!tJ5!#<Z%28O5S4D!|bA!#CC&!#5@%4E!v=/F!tQ7F!tQ&GO1S4HO5S4I!w;C!s|1J!s|7J!s|&KO1S4LO5S4M!s|;|!sm%NO!#Gg'Q2SO2S4OO5S4P!xpD{O1S4Q!t^,R!t^&SO5S4S!vM@!s]/T!}=34T!u:&UO5S4!#:=;!se&!#:=&QQ2XQ!#J\%3O1O2!#;s$4XO5S4Y!uCC!#Pv&!sz%ZO!#BC14Z!ta&[O5S4\!st:4!#Nw$4]!se4]!se&^O5S4_!xUD>O1S4`!t^,a!vA4a!sw&bO5S4c!w2A!so-d!so4d!so&eO5S4f!w2;!#5I$4gO2Q2@g00Z2!sg+g!sg&hO5S4!#K+>RQ!#T8$!sq%j!z{7j!sr&kO1S4lO5S4m!~PC12Q1WO1S4n!x//oO!#MC+4p!w6D!sb0!#:r34!#:r%4rO5S4sg00[ES4tO2S4uO2S4vO2S4wO2S4xO2S4yO2S4zO2S4{O2S4|O2S4}O2S4~O2S50O2S51O2S52O2S53O2S54O2S55O2S56O2S57O2S58O2S59O2S5:O2S5;O2S5<O2S5=O2S5>O2S5?O2S5@O2S5AO2S5BO2S5CO2S5DO2S5EO2S5FO2S5GO2S5HO2S5IO2S5JO2S5KO2S5LO2S5MO2S5NO2S5OO2S5PO2S5QO2S5RO2S5SO2S5TO2S5UO2S5VO2S5WO2S5XO2S5YO2S5ZO2S5[O2S5\O2S5]O2S5^O2S5_O2g00[aS5`fJfIQ1B!#YQ;5aQ1Of8f8f3g00]6S5bQ1:g00]PS5cO1g00^TS5dQ5cg00_6S5eg00`:S5fQ19f8O2!#V=$Q1Cg00``S5gg00aFS5hg00alS5iO3S5jf0Q5jg00bRS5kQ5gQ5h!s+$gp-0f0Q4tg00bnS5lQ5li221cn0112200030!s#$i231epB0123g00cKS5mQ5if0O6Q5lg00cgQ5lf!xS$ni242H0pB2124i253Heq!s3$5i261x!sk$6S5oQ1NQ1OQ1OO2dQ5b!#ai$dFS5pf8Q1\O2O2O:Q2<Q2JQ5_g00dfS5q!vp$5aQ2EQ2IQ2If3!sb$:Q5cO1Q!vH'f;S5rQ!vC$Q2I!vD-Q!v?$g?S5sQ!v:%tf0Q5tQ!v5&s!v5/5lQ4tQ5l!v'3!u~%Q!uy/Q5n!ug%!u`%!u['u!u[&2E!u[+Q5pQ2IQ1YQ1ZQ2!yj$v!ub-LQ5^Q!yO&5aQ2Kf4f4!u[6Q5e!uV%f4!uU+!t=,K!t=/f4!vm1VQ5]!t1/PQ2UQ2U!t3?Q2U!t46P!uK1U!t51[Q5\g00geS5w!t:+>!s%jC!#4h+!#4n%5x!s93!sI5yQ5xfHQ2WQ2Z!yO9i;S5zQ5xg00j?S5{fHQ!s\$O3!uP$2S5|Q2:Q1DQ1MQ1Dg00kNS5}g00khS5~!sS&2S60f0O2i271n!xz$7!sY$DQ2D!}a%l?S61g00l_S6!#pS$2g00m?S63O3Q5}f2f1O2!#rH$S64Q5}!sK%Q1CQ61Q62!sG%Q63O3S65!sO%Q65Q5}f3f2!sa'g00m_!s`%f1n2001!{$%120!~6'81m!tp$8!tv%S66!ty&64pB1!s>$1!s>$7f0Q60Q1MQ5b!tR$3O2S68O3!{_%Q!#rK$HO2S69f2O6S6:Q!~D$g00nBS6;Q5yO1S6<!{\$d!y^'P!wU$EO2Q1PQ6<Q6;Q!x9$2S6=!sM,6=Q1XO2dS6>g00nbQ1C!tr$9Q1MO3!s4$=Q6;Q69O1S6?Q6;Q1MO1S6@O3S6Ag00oI!uN$=!s`%O1!sI$C!#iM%D!x:%on!sp+f1!sI$f0O1!t-&D!vf$3g010K!vq%O3i291y!vW$9!~Q%Q69Q6?!{{&6?O2Q1MQ6@!s7'@O2O<f2O4S6BQ6Ag010nS6C!tz&D!|g&6@O2S6EQ6C!vs&JO2S6FO1S6G!sI';Q6F!vD%Hg011SQ1ZQ1[O2S6Ig012;S6JQ1OQ1ZO2!#6g&[O2Q!s<&\!y7'!yx'K!sK'ZO2S6LQ4tg012W!s|%f1O3pB!yE%:2Ha!ua$:S6MQ!sP$!sa'!s{/!sF$NQ1=g013;S6Og013[S6PO1Q1>Q6PO1g014GS6QQ1=f!u?$Rg014eS6S!#nR%15CS6Tg015gS6U!s;'6RS6Vg0171S6WQ6Wg017QS6Xg0181S6YQ!sQ&Q6VQ!sG$Q!sB%US6Z!t^%9@S6[!xx$OO2g019cS6\g01:JS6!#wA$!{@$^O4g01:mS6_O7S6`g01;MS6aQ6WO1Q6`O8g01;o!t>,XO2S6bg01<Qf0f2Q68!}d%g01=Cf0f2!}f&dg01=o!tO%f1O3O4S6ci2;4__ff!|[$;i2<8__varmap!s8$<i2=5__wit!s5$=i2>4__x1!wQ$>!sr$NQ1O!#3%$!s0$1!wT0>f0fOf7O2i2?7__arith!sp$?i2@7__sat1!#=I$@i2A!s7&1!s7$Ai2B5cstr!sF%Bi2C4cstr!s4$Ci2D3HL!sA%DS6dQ!{?$Q6DQ6EQ6GQ6HQ6IQ6KQ6MQ!y#$Q6OQ!xu/Q6RQ!xa&Q6T!x+7Q!xC9Q!x>'>NS6e!t$$^Q!xG&XO2O3Q!xD$?1!sA$!s>%!{t$9O3O4Q!xD%fQ!x?+fO8Q6bQ6c!wI%!w=%!w4%!w+1Pf0!t0$!{X$!s8&1!s8,!w<46O2!w1%!v~%!vs%!vj%!vb%!v['gg01?TS6h!t8$!#<C$YO1!s-$ZO1Q1\Q1\Q!sE+1=!#8E%5p!sQ%Q2Z!#3o%!sD-!~@'iQ5pO2S6j!whE!wk5g01@!vf%!}e$2O2f!s:$O!w\$O4!x0,!wq>Q6^g01@mS6kQ!ww&!|}%!$%{%2S6lg01ATS6m!sU%Q6lO3!wt+!wdAi2E4__x2!s4$E!u{'CQ1=f0!wh%2Xf0f1O2O2O3!we%!s+$Ef0f:!#Qk%N!#v9+!w{IO8!w8'\O2O8OAQ2<Q2`Q5[Q!#A++!#?^'^Q2_f3Q5|Q6:!#:w&<Q2^O2d!#;q$Q1P!sL$EO2Q!#;E$6>Q6dQ6g!#BF,_!#BF&!t;%cQ5ZQ!#G?,bf=f=!#CS7!#G8%f=!#CR5b!#D`/=Q!#Ek/gQ5Y!#D`-f!#I/$!#D`?1O!t4'S6n!t7-f!#Dc/!#9-%O2S6o!t;&iQ5XQ!#Dau!s%:5y!#D^;6p!s1,q!sL;!sI,rQ2CfHQ1[Q2h!v98zQ2CQ5{fHQ!sR$!#E&&!#E#-Q5}Q5~!sF&2S6sf0O!{9%7Q66Q!#Bc$sQ1MQ!#BX,!#BN$!yX&6;Q6rO1S6tQ1[!yo01[!#BF+tQ6;Q2CO1S6uO2S6v!#BI,v!#BI$!z64h!z61oQ5Wg01B7!wp+lQ2EQ2mQ2nO1!#H,71CL!y4$;!tW$!zB4l!#Jn0!so%!#W[%3!#cc$!zR,vQ5Vg01DPS6!yBG6r!wy7xQ2BfHQ2qQ2u!wy;B!wy&xQ2B!wy?!sF$2S6y!wy7y!wy:u!wy'xO1S6zQ2q!~j1qQ2T!wy&z!wy$B!#6#${!wv-{!wv/g01EfS6|Q2tO1!wp&zQ5U!#3$-xQ2yQ2y!#3&>Q2y!wg6x!wg1y!#3+0}Q5T!t5/|f<f<!#47?<!t26|!#47/<!t1032Q5S!t1-30!vC$yg01G;S6}!#9>'~Q31!uU@6~!tI530!uU031!tJ15Q5R!#5[,34f7f7!#TH?7!t264!uU07!#S9/39Q5Q!#5Q~!#5Q-6!#S6C!s$AS70!#5F$37Q38!#5FA!sR$!|K>!sF%2S71!|K671!#5FA70O1S72Q37!|K037!#5F'72Q6uO2S73!|F,73!#5>838!#5>/3;Q5P!xf/:f6f6!xf@6!xf6:!xf06!xf1=Q5O!t1/<f5f5!t1@5!t16<!t105!t11AQ5NQ6!yqt70!y@E!s$1S74Q2AfHQ3?Q3@!yN;A!yN&4Q2A!yN?!sF$2S75!yN75!yNC4O1S76Q3?!yN1?!#6s'76Q6;Q2AO1S77O2S78!yV-8!yV:@!#3>&!yV%FQ5M!#4b-BQ3EQ3E!#4M?3!#;e53B!#4M0E!#4M0IQ5L!t5/HQ3DQ3D!t5AD!t56H!t51D!t51LQ5K!t5/J!vP$EQ!#6{+79Q3K!tE@79!tE6J!tE1K!tE1RQ5J!tE/MQ3NQ!$4~'jO1S7:O2S7;!#uT$7<Q3Q!tRA!#9r53M!x=$!#N=,7<O1!t]$QO1Q5vQ5v!#N=;!tA$Q6j!sG,3NQ7;O1Q3NQ3PO1Q3OQ3O!sf63N!sQ%Q3PQ5bQ6iQ3NO2!#SO`!#NE?!#S307:!#S3$kQ!#N5%e!sK63C!sK%!s3%O!s3-!#yn'!#NfIQ!#NU&!#SO$7:O2!$7m%!s6$3C!#z`%!t#/!#SS'AO1!#NTO!tx$8!s5+!yi$8!yi&VQ5I!#<[i74!#5ND!s$%S7=Q6qfHQ3SQ3!#k98zQ6q!#5T%=Q6q!#hH'7>!#5W6!sI$2S7?!#5W6?!#5W7S7@!#EO+7=O1S7AQ3S!#50+1PQ3S!#<&+AQ6;Q6q!~;%B!#5W,B!#ej%7C!#ER'GYQ3T!#EO&3YQ5H!#9k,!ur+WQ3Xf3Q7>Q!tY+7AQ3!#g=03W!#7,$!tA%!t2'!#3%,X!#6f0]Q5G!t;7[Q3\!t;6[!t;1[!t;B\!t;1aQ5F!t;7^Q3`!t;6^!t;1^!t;86|Q3_!vZ+dQ5E!t07bQ3c!t06b!t01b!uEBc!uE1gQ5D!t;7eQ3f!t;6e!t;1e!t;Bf!t;1jQ5C!t;7hQ3i!t;6h!t;1h!t;Bi!t;1mQ5B!t;7kQ3l!t;6k!t;1k!t;Bl!t;1pQ5A!t;7nQ3o!t;6n!t;1n!t;Bo!t;1sQ5@!t;7qQ3r!t;6!#Pg03q!t;Br!t;1uQ5?!#<n-tf:f:!#OB?:!#<N5tO!#=z,f:!#=y0xQ5>!t1/wf9f9!t1@!#?,6w!t109!t11{Q5=!#G'u!s%~!s%$7=!#9OD!s$qS7DQ!twV!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%L7D!$$-D!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$IS7EfHQ3yQ3z!$v097E!$v0%DQ7E!$v0+F!$v06!sI$2S7G!$v06G!$v09H!%+d,DO1S7IQ3y!$l,0y!%+d+I!sN$E!$v0$J!sM,7J!$v0&K!$k73z!$k7/40Q5<!$lL-DQ!u{%|Q3~f3Q7FQ7H!s|'IQ3|!tZ1|!$lL%!tJ$!t;+6|Q3}!$sg&41Q5;!${F,!t0'1pQ1q!t051p!t001p!$xn$!t02!uE+1q!%5[/45Q5:!uE642Q44!t;542!t;042!uE;43!uE+6Q59!uE7tQ1u!uE6t!uE1t!uEBu!uE17Q58!t;7wQ1x!t;6w!t;1w!t;Bx!t;1;Q57!vZ78Q4:!vZ68!vZ18!vZ<9!vZ+<Q56!uE7}Q1!z'61}!uE1}!uEB~!uE1=Q55!t;622Q23!t;52!xy122!t;A23!t;1CQ54!vZ7@Q4B!vZ6@!vZ1@!vZ<A!vZ+DQ53!uE77Q28!uE67!uE17!uEB!%?204IQ52!$to~!$toy!s%~!s%~!s%~!s%~!s%s7E!#=7D!s$~!s$>S7L!sKE!s$~!s$~!s$KS7MQ7LfHQ4FQ4H!#AS:L!#AS%MQ7L!#AS+N!#AS6!sI$2S7O!#AS6O!#AS9P!#5#%6;Q7MO1S7QQ4F!#6H0F!#AS+Q!sN$L!#AS$R!sM,7R!#AS&S!#6g,G!#6g'MQ51!#7q-!up'JQ4Lf3Q7NQ!tW+7QQ4J!tO1J!#7q%!t?$!t00K!t0+PQ50!%M],4NQ4OQ4!%c,@4O!%,[44NO!%,[,Q4O!%Ma/4SQ4~!%-g,4RQ2SQ2S!%EE?2S!t56R!t502S!%-k/4VQ4}!vN-1FQ1GQ1HQ1Ig01HnS7TQ7TQ!&oJ17U!%Ms$4TQ4U!%MsBU!%MsAU!%Ms%V!yc7V!%MsBUO1S7WQ4T!u\$!%4#&4T!y`,WQ!%Mk$X!y[-X!%Mk84U!#H,0YQ4|!wJ/WQ4XQ4X!wJ@4X!wJ6W!xY1X!wJ1\Q4{!#>[,!wJ-!wB$K!wE4YQ6pfHQ4ZQ4[!%Cd:p!wE&YQ6p!~,,Z!wH7!sI$2S7[!wH7[!~,:\!~,-YO1S7]Q4Z!|\1Z!%Cd+]Q6;Q6p!~,%!%@6,7^!~,'_!wS4[!#@d0_Q4z!#Ay-!u{']Q4^f3Q7ZQ!tb+7]Q4]!tZ1]!#Ay%!tJ$!t;6^!t;1cQ4y!#3M-!t;'aQ4b!t;6a!t;1a!#3M%!t;;b!y}1fQ4x!t;7dQ4e!t;6d!t;1d!t;Be!t;1iQ4wg01IL!t=4gQ4h!t=6g!t=1g!%z~$!t=<h!&9'&K!z2%!tE&mQ4v!uZ7jQ4l!tC6j!tC1j!uZ86|Q4k!#7>'pQ4u!#7>-oQ!%sE&!%rx-4o!~V$!%re%4sQ4t!#5U8Q1J!#5P6`!%bm$4qQ4r!#5P:!%bm&`!%bmA`!%bm%a!}-7a!#5PB`O1S7bQ4q!vI1!%l:+7b!%bm%cO!#5r'7c!#5P9!%Bh,5mO4!s$~!s$>Q1cQ1AfJfIg01JbS7d!'#m&DO2S7e!&}M&DQ1OQ2CO4Q7dQ!s=/2EQ2A!s=6K!sT9P!s=9W!s=9^!s=9b!tA9f!sT81[!sk9lQ2!&r$$!sB6q!t/9x!s=9|!s=830!s=94!t]837!s=9:!s=9<!s=9?!tA9B!s=9H!s=9J!s=9M!s=9S!tX9W!sT9[!s=9^!s=9!xV93e!s=9h!s=9k!s=9n!s=9!xh93t!s=9w!s=9y!s=9!y>91p!v`842!sT9t!{K9w!sk98!sk9}!{y92!sk9@!sk82!zp94F!sT84!yl94N!sk9R!sT9T!s=9!z'94Z!t&9]!s=9a!sk9d!s=9gQ2@!s=6j!sT9o!tA9!z'&6OQ7eO1O3!s$~!s$>Q7dQ1=f8!s-%Q2I!s7&4!s7'U!s/'Z!s/'_!sI&=!s7&1O!s@'h!s/'!&'k%!s4&u!s/'y!s`&<!s7&3!sI&f7!s7'!tV&f6!s-&5!s?'@!s/'E!s/'D!s/'K!s/'Q!s/'!u&'3X!s/'\!s/'`!s/'c!s/'f!s/'i!s/'l!s/'o!s/'r!t]&:!s-&9!s?'z!s/'~!s/&1q!s/&4!v`'1!uu'1x!sA'!sm&Q1!s\'2!wN&Q4B!s8'!wX'4H!s/'L!s/'!w6+S!s8'!ug'4!ug'4[!s/'^!s/'b!s/'e!s/'!wu'4!ug'!x8+4rQ6!&=\%3!s$~!s$?5e!'8f%JfIQ1eQ2;!s9$fQ1gQ1h!'?nA9f4!'?p%Q1i!'E0'4O5fIQ29O4g01KB!sjD!s^+fIOFO6O4i2F2SHpB012Fi2G2S!&[;$Gi2H2HL!s2$Hi2I2HC!s2$Ii2J1B!s1$Ji2K1!s`%Ki2L1P!s1$Li2M1W!s1$Mi2N2pv!s2$Ni2O3st!t'%Oi2P2l!s?%Pi2Q2m!';a$Qi2R3wb!&Pp$Ri2S2wr!s2$Si2T2cs!s2$Ti2U2bb!s2$Ui2V2bh!s2$Vi2W2bp!s2$Wi2X2bw!s2$Xi2Y2b!tG%Yi2Z2b!u5%Zi2[2b!u6%[i2\2b!u7%\i2]2b!u8%]i2^4bod!&RX$^i2_1S!s1$_!s+$8o").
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
  eapply jg_u32A; [exact H | exact C | exact L | nia | nia | exact S0 | exact SH | apply ZdInitRepU.swrap32_mod].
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
  DS6a.ds6a_arrays m S (ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B).
Proof.
  ltac2:(KReplay.run1z (kr_t_ZdInitRepA ()) [] "#%a;p%1p%2p%3p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1g002;S19Q10Q11Q15!sE%:O1pB1000g002]S1;g003;S1<Q1:O1S1=Q!s%-g003[S1>Q!s%-g0049Q1;!s%>g005Qg006VS1?fFfEg007^S1@fDf4f9f8f7f6f5f3f2f1f0O;O4g0091S1Ag009KS1Bg009jS1CQ1:fEO2g00:Jg00:ig00;Fg00;dg00<Bg00<`g00=>O1!s$,S1DO3g00=\S1Eg00>8S1FfGO2Q!s5%VS1GfHg00?3S1H!v{2?QS1I!s4$!s++I!s2'!w;&JO1S1KO1S1L!t?'M!tN1N!u&$@6Q!t,&!s_&O!s6$!wi$PO2S1Q!sM$NiS1Rg01LXS1SQ1?fJQ1GfIQ!ti,!t^2!st&T!t<'U!s/'VO2!s\$!y+$Wg00PFS1XQ1Xg00PeS1Y!sM%Z!sK$!uU2I!y:&!u=/[g01M[S1\!xD$1Nmg00GbfHfGfFfEfDfCfBfAf@f?f>f=f<f;f:f9f4OAS1]O1O2O7g00QDS1^Q!uQ7IQ!u2,_O2Q1WQ1ZQ1[Q!t@'PMQ!so'S1`Q!sm:!vC/!uI/4!t&'a!uI,b!s/'c!t>,!v'53!u~1d!t_+Qm!t_-eQ!uN=!t6+f!t6,!sm,S!uN/g!uN>!we/!uZ+!z>$hO1S1i!tt/j!s/'k!uQ0aO1S1l!tI+T!u8/m!u8>!su+n!su,!sm,VK!sm-o!w`A2Q!|-/S1pO2Q1O!tn'6O1S1q!t#+Wi!t#-r!t#D!vE+L!t0,!t6's!u/&X!s%$Z!s;%t!yv/YE!t;-u!wKPh!t>3!t,%v!}9&3O1!tD$YO1!t?/Z]!t?-wO2S1xO2S1yO2S1zO2S1{O2S1|O2S1}O2g01\6S1~fJfIQ1@fHf8!|u-!#6D$4O;S20!u['!s%~!s%~!s%~!s%~!s%~!s%~!s%St!{N7!s$~!s$~!s$~!s$~!s$3S21!x4U!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%C!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%~!s%N2!$$-E!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$C!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$~!s$IS22fHQ1VQ1WQ1[f3g00]6S23Q19g00]PS24O1g00^TS25Q24g00i;S26Q22g00j?S27fHQ21Q22O3O2O2O2S28g00M;S29Q1BQ1DQ1Bg00kNS2:g00khS2;!sX&2S2<f0O2i201npB0120!sY$BQ1^Q1Ag00l?S2=g00l_S2>f1f0O2g00m?S2?O3Q2:f2f1O2!%%J$S2@Q2:!sK%Q1AQ2=Q2>!sG%Q2?O3S2A!sO%Q2AQ2:f3f2!sa'g00m_!s`%f1n20010!s#$12!s-%0i211m!tp$1!tv%S2!tv%BQ2@pB1!s>$1!s>$Cf0Q2<Q1DQ23!tR$?O2S2DO3i222H0pB2122Q!%%S$HO2S2Ef2O6S2F!uh%``S2Gg00g?S2Hg00alS2IO3S2Jf0Q2Jg00bRS2KQ2GQ2H!s+$Gp-0f0g00bnS2Lg00[ES2MQ2Li231cn011230003!u@'41e!u:$4g00cKS2NQ2If0O6Q!sc$cgQ2Lf0O2S2O!tz%i253Heq!s3$5i261x!se$6S2P!%&p$nBS2QQ2!ye$RQ1VO2dQ!sB$Q1G!s%$Vg00Q_S2SQ1Wg00R\S2TQ1[!$vh&O2S2UO2S2VO2Q1OO2Q1GQ2RQ2QQ22!sE%W!sz-FQ1WO2dS2Xg00nbQ1A!wM$EQ1DO3!s4$;!sa$EO1S2YQ2QQ1DO1S2ZO3S2[g00oI!x%$;!s`%O1!sI$AQ1;O1!xB%g00on!sp+f1!sI$f0O1!t-&B!yA$3g010K!yL%O3i271y!v7$7!v=%Q2EQ2YQ23!sl$YO2!y%$Z!s7'ZO2O<f2O4S2\Q2[g010nS2]!tz&^!u`&2ZO2S2_Q2]!yH&JO2S2`O1S2a!sI'QQ2`!vD%bg011SQ1OQ1PO2S2cg012;S2d!vS$!vw$!v^%PO2Q!s<&Q!{j'!|S'e!sK'OO2S2fQ2Mg012W!s|%f1O3pB!y^%82Ha!ua$8S2gQ!sP$!sa'!s{/!sF$h!$|-$3;S2ig013[S2jO1Q1<Q2jO1g014GQ1;f!u<$kg014eS2l!wX$g015CS2mg015gS2n!s;'6RS2og0171S2pQ2pg017QS2qg0181S2rQ!sQ&Q2oQ!sG$Q!sB%US2s!t[%9@S2t!xu$FO2g019cS2ug01:J!s;$3O2S2vO4g01:mS2wO7S2xg01;MS2yQ2pO1Q2xO8g01;o!t;,qO2S2zg01<Qf0f2Q2D!#49$g01=Cf0f2!#4;%dg01=o!tL%f1O3O4S2{i294__ff!|y$9i2:8__varmap!s8$:i2;5__wit!s5$;i2<4__x!#4@$<!sr$EQ1F!#5V$!s0$1!wN0<f0fOf7O2i2=7__arith!sp$=i2>7__sat1!#4N$>i2?!s7&1!s7$?i2@5cstr!sF%@i2A4cstr!s4$Ai2B3HL!sA%BS2|Q!{9$Q2^Q2_Q2aQ2bQ2cQ2eQ2gQ!xy$Q2iQ!xo/Q2kQ!x^&Q2m!x%7Q!x@9Q!x;'>NS2}!t$$vQ!xD&NO2O3Q!xA$?1!sA$!s>%!{n$8O3S2~O4Q!xG$30Q!xB+!t6>Q!t1&!t72!%,@12Q!%7B&!#<R%31!tX%!sT5!%,t-i!#=2332!u8&Q!tx+O8Q2zQ2{!y8%!y+%!x{%!xs1Gf0!uw$!}A$S33!#73'f1Q31O2Q32!sC&!y646O2S34!y-%!x{%!xp%!xg%!x_%!xX&35OAQ1RQ1`Q1}Q!%-g%20!#=t$fHQ1_!#?>&Q28Q2F!#7h%2RQ1_!#8s3_Q!#8N+!#8>%XQ2|Q!t3+eQ1|!t37c!t3$d!t36c!t34cQ2SQ1WQ2TQ1d!#9v+O2S36!tK@gQ1{!tK7f!tK<f!tK4fQ!t3BmQ1z!t37k!t3$l!t36k!t34k!uX-l!uX17!tK@oQ1y!tK7n!tK<n!tK4nQ!t3BrQ1x!t37pQ1OQ1q!t36pO2dQ1AQ2Gg00aFS38Q2IO3S39f0Q39Q!#AA$38!#AA,Q2MQ2LQ2L!#A22!#A,$Q!#A$-Q!#@t&!s+$5!#@h%3:!uK-p!vp$O!vp$q!vp/!u`2PQ2fd!ud0uQ1wg01]N!uf'!$'zU!s%~!s%~!s%~!s%~!s%~!s%~!s%222!#9?2!s$~!s$PS3;!sKE!s$~!s$~!s$KS3<Q3;fHQ1s!#;a+3Q19Q24O1Q25Q24Q26Q3;Q27fHQ!sU$!#S`'3=Q!#S[,Q2:Q2;!sI&2S3>f0O2!#SL%2BQ2Cf0Q3>Q1DQ2DO3!#5<$Q!#P|%3?Q!#5:$2QQ3<O1S3@Q1s!#7v3s!#=&%W!#NR$3@!sV$;O1O2S3A!#8-+!#Cvu!#Bq`s!#BP7!%JR12Q1K!wi7B!#BUW!#BC01sO2Q3B!#BC5Q!#B;JCOAg01^g!#93&!yQ+v!%K%+[f3Q3=Q3?!w~&3@Q1v!x54vQ2S!sZ+2U!#:X$!#:f&Q!x7&!#Sc'!s?'!#:j$COAO4!s$1g01`>!%K[$]O3ei2C2SH!v#$Ci2D2S!#<V$Di2E2HL!s2$Ei2F2HC!s2$Fi2G1B!s1$Gi2H1!s`%Hi2I1P!s1$Ii2J1W!s1$Ji2K2pv!s2$Ki2L3st!t'%Li2M2l!s?%Mi2N2ml!s2$Ni2O3wb9!s3$Oi2P2wr!s2$Pi2Q2cs!s2$Qi2R2bb!s2$Ri2S2bh!s2$Si2T2bp!s2$Ti2U2bw!s2$Ui2V2b!tG%Vi2W2b!u5%Wi2X2b!u6%Xi2Y2b!u7%Yi2Z2b!u8%Zi2[4bod!#Uq$[i2\1S!s1$\!s+$1o").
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
  let D := ZdInitRepU.twinI body bW bP bH bB b0 bw bp bh bb cs wr wb9 ml lv st0 B in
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
