(*            (shared C5               , rules                ):                              ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* RETARGET (                    , C-ZINST batch 1,          ;            's              ): retarget_r5 FIXED the 11-15 image
   range in apaA_fp (the 11-15 bounds as literals) -> rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo). Nothing else
   changed. Comment reworded        (no literal addresses in my notes), text otherwise as           *)
(* BOTH-image text Both/DUA/Zd/ZdParamsA1.v (b5 (                ), seat of             ,           ), handed in in
                          NOT BUILT when handed in. How it was made, in the words of its draft header:
   DRAFT (b5 (                ), seat of             ,           ): the NON-WALK part of the both twin of                     under the split by name (                 ; the walk is in ZdParamsA1W.v), NOT built, NOT a delivery. AT THE BOTH IMAGE (rules                         ; both listing l.99081-     ): the frame is 112 bytes and holds s10 and s11 too: [apaA_frame] IS RE-STATED WITH TWO MORE WORDS (x26, x27, after x25); [apaA_geo] and [apaA_fp] take the frame's size 112. The lemmas keep their statements. The comment below is the ASan template's: ITS OFFSETS AND ITS 96-BYTE FRAME ARE THE ASan IMAGE's (the both epilogue is at + 0xcc). *)
(* reloc14 424e155fa8c467859c94e8e422b6ee78 *)
(*              (ASan deflateParams, the raw walks, part 1,           ;             ): deflateParams on the set-17 dsl
   ASan image (partd/dis/a_deflateParams.s is set 16; the offsets are the same) in the footprint form, ZdPrimeA1's
   recipe: [apa_epiA] the epilogue (+ 0xb4); [apa_headA] the 96-byte frame, deflateStateCheck inline, level -1 to 6,
   the argument checks (unsigned strategy > 4, unsigned level > 9: a return of Z_STREAM_ERROR), else on to + 0x144
   (the strategy / function comparison). U: DU/Zd/ZdParamsRawU.dp_entry / dp_args. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DU.Sp Require Import USpTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require A_u16.                           (* shz_rd *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require Import ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_hclearA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Sp Require A_flag.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_drkStmt. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require Import A_dkitF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.Zd Require ZdPrimeA1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Sp Require Import FpKitA.   (* LAST: the footprint kit *)
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.

#[local] Abbreviation mem := (word -> option byte).
#[local] Abbreviation rt_cellsA := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.

Definition A_DPA : Z := AddrAU.f_deflateParams.

(** BOTH image: the frame at sp - 112: 8 spare bytes, then s11 .. s0 and ra (the ASan frame: sp - 96, s9 .. s0) *)
Definition apaA_frame (sp : Z) (m : mem) (j : list byte) (x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 x25 x26 x27 : word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Step.rw_cells OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.DAUImg.psegs m (sp - 112) [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x27; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x26; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x25; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x24; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x23; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x22; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1].

(** where things lie: the frame on the thread stack in HighMem; the z_stream pv and the state S (application memory)
    apart from it and from each other *)
Definition apaA_geo (sp lo pv S : Z) : Prop :=
  lo + 112 <= sp /\ sp mod 16 = 0 /\ sp <= 2 ^ 47 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.HIGHMEM_LO <= sp - 112
  /\ 0 < pv /\ pv mod 8 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng pv 112 /\ (pv + 112 <= lo \/ sp <= pv)
  /\ 0 < S /\ S mod 8 = 0 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 5968 /\ (S + 5968 <= lo \/ sp <= S)
  /\ (pv + 112 <= S \/ S + 5968 <= pv) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= pv /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= lo.

(** the footprint: the image, the frame, the z_stream and the state with their shadow *)
Definition apaA_fp (RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint) (sp pv S : Z) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (sp - 112) 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG pv 112 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of pv) 14
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 5968 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shadow_of S) 746.

(** deflateParams' level after `if (level == Z_DEFAULT_COMPRESSION) level = 6` *)
Definition lvlA (level : Z) : Z := if level =? -1 then 6 else level.

(** bltu c, x against a small constant c: unsigned, so a negative x fails it too *)
Lemma ltu_cA : forall c x, 0 <= c < 2 ^ 31 -> -2 ^ 63 <= x < 2 ^ 63 ->
  bv_ltu (Z_to_bv 64 c) (Z_to_bv 64 x) = true <-> (x < 0 \/ c < x).
Proof.
  intros c x Hc H. unfold bv_ltu. rewrite !unsigned_lit_wrap, Z.ltb_lt.
  rewrite (Z.mod_small c) by lia. Z.div_mod_to_equations. lia.
Qed.

(** bne / beq on two small values *)
Lemma eqb_lit_neqA : forall x y, -2 ^ 63 <= x < 2 ^ 63 -> -2 ^ 63 <= y < 2 ^ 63 -> x <> y ->
  bv_eqb (Z_to_bv 64 x) (Z_to_bv 64 y) = false.
Proof. intros x y Hx Hy N. unfold bv_eqb. rewrite !unsigned_lit_wrap. apply Z.eqb_neq. Z.div_mod_to_equations. lia. Qed.

Local Ltac sh_atx E X B a k :=
  replace (Z.shiftr a 3 + 2147450880) with (X + k)
    by (let E' := fresh "E'" in pose proof E as E'; unfold id in E'; symmetry; apply (shb_off B); [lia | lia | exact E' | lia | lia]).
Local Ltac sh_rd H k := A_u16.shz_rd H k.
Local Ltac hide H := let T := type of H in change (id T) in H.
Local Ltac unhide H := unfold id in H.