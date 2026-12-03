(*            (shared C5               , rules                ):                            ,                 11-15 text                             (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (                ), seat of             ,             the NON-WALK part of the both twin of                  
   (template md5         ) under the split by name: want_def's addresses on the BOTH image (       , 576 bytes, 144
   instructions; ASan: 1240 bytes, 310), its frame, the window-bits choice, and the byte arithmetic the walks close
   with. The walks are in A_wdsegAW.v. THE BOTH CODE against ASan's: the fresh z_stream comes from ONE call of
   new_stream (ASan: dsl_zalloc(V, 112) and three inlined hook stores); the five choice bytes come from FIVE CALLS of
   dsl_u8 (ASan read them inline behind V's shadow checks); the store `*hn = n` is behind a UBSan alignment test of
   hn as well as its shadow check; level lives in s4 and the window bits in s3 (ASan: s3 and s4).
   So: A_WD_CREATE, A_WD_RET, A_WD_NONE, A_WD_INIT, A_WD_RET_DI, A_WD_RET_NOTE, A_WD_RET_HPUT keep their names with the
   both image's offsets; A_WD_RET_ZA (the ra of the dsl_zalloc call) is A_WD_RET_NEW (the ra of the new_stream call);
   A_WD_U1 .. A_WD_U5 (the pcs of the inlined reads) are A_WD_RET_U1 .. A_WD_RET_U5 (the ras of the dsl_u8 calls);
   hookA has no twin (the hook cells are new_stream's). wd_frameA and wbA are the template's. The template's Ltacs for
   the inlined reads (u8_prelude, u8_opnd, u8_close, modk_mask, modk_any, modk_val) have no use here and are left out. *)
(*         (ASan want_def site,          ; DRAFT           ): the machine segments of want_def on the dsl image, in the
   footprint form (evtF over RNG): the twin of                's walks. Inside want_def: s0 = hn, s1 = the stream,
   s2 = V, s8 = SHB (read through the .got slot); want_def's 96-byte frame at SP - 96 holds n at +8 and the ten saves
   (s8 .. s0, ra) at +16 .. +96. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst CellBridge.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Open Scope Z_scope.

Definition A_WD : Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def.                               (**         *)
Definition A_WD_RET_HGET : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0x54)).     (** ra of [jal dsl_hget],         *)
Definition A_WD_CREATE : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0x84)).       (** the create path,         *)
Definition A_WD_RET : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0x1dc)).         (** a0 = s1 ; restores ; ret,         *)

(** want_def's frame after its prologue: n at +8, the ten saves at +16 .. +96 *)
Definition wd_frameA (j0 : list byte) (nw x1 x8 x9 x18 x19 x20 x21 x22 x23 x24 : word) : list OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.cell :=
  [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.CB 8 j0; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 nw; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x24; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x23; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x22; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x21; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x20; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x19; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x18; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x9; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x8; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib.Cells.C8 x1].

Definition A_WD_RET_NEW : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0x8c)).      (** ra of [jal new_stream],         *)
Definition A_WD_NONE : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0x1d8)).        (** s1 = 0 ; the return,         *)
Definition A_WD_RET_U1 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0x9c)).       (** ra of the first [jal dsl_u8],         *)
Definition A_WD_RET_U2 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0xd8)).       (** ra of the second [jal dsl_u8],         *)
Definition A_WD_RET_U3 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0xe4)).       (** ra of the third [jal dsl_u8],         *)
Definition A_WD_RET_U4 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0x138)).      (** ra of the fourth [jal dsl_u8],         *)
Definition A_WD_RET_U5 : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0x160)).      (** ra of the fifth [jal dsl_u8],         *)

(** want_def's window bits from the base choice bs and the wrap choice w (ZArmsGen.want_def's base / wb_of) *)
Definition wbA (bs w : Z) : Z :=
  let base := if ((8 + bs =? 8) && negb (w =? 0))%bool then 9 else 8 + bs in
  if w =? 0 then base else if w =? 1 then - base else base + 16.

Definition A_WD_INIT : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0x184)).        (** deflateInit2_'s call,         *)
Definition A_WD_RET_DI : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0x1ac)).      (** ra of [jal deflateInit2_],         *)
Definition A_WD_RET_NOTE : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0x1d4)).    (** ra of [jal dsl_note],         *)
Definition A_WD_RET_HPUT : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_want_def + 0x228)).    (** ra of [jal dsl_hput],         *)

(** the window bits when the base choice is not 0 *)
Lemma wbA_nz : forall bs w, 0 < bs < 8 ->
  wbA bs w = if w =? 0 then 8 + bs else if w =? 1 then - (8 + bs) else 8 + bs + 16.
Proof.
  intros bs w H. unfold wbA. replace (8 + bs =? 8) with false by (symmetry; apply Z.eqb_neq; lia). reflexivity.
Qed.

(** an exhaustive check over the first k naturals (the both code computes "b % k" of a byte by multiplications) *)
Fixpoint wdA_checkN (k : nat) (f : Z -> bool) : bool :=
  match k with O => true | S k' => f (Z.of_nat k') && wdA_checkN k' f end.
Lemma wdA_checkN_sound : forall k f, wdA_checkN k f = true -> forall b, 0 <= b < Z.of_nat k -> f b = true.
Proof.
  induction k as [|k IH]; intros f H b Hb; [lia|]. cbn [wdA_checkN] in H. apply andb_prop in H as [H1 H2].
  destruct (Z.eq_dec b (Z.of_nat k)) as [->|NE]; [exact H1|]. apply IH; [exact H2| lia].
Qed.

(** two expressions of a byte that agree modulo 2^64 on all 256 bytes give the same word *)
Lemma wdA_byte_wz : forall (g h : Z -> Z),
  wdA_checkN 256 (fun x => (g x) mod 2 ^ 64 =? (h x) mod 2 ^ 64) = true ->
  forall b, 0 <= b < 256 -> Z_to_bv 64 (g b) = Z_to_bv 64 (h b).
Proof.
  intros g h H b Hb. apply Z_to_bv_eqm. apply Z.eqb_eq.
  apply (wdA_checkN_sound 256 (fun x => (g x) mod 2 ^ 64 =? (h x) mod 2 ^ 64) H b). change (Z.of_nat 256) with 256. exact Hb.
Qed.

Lemma wdA_land7 : forall b, 0 <= b -> Z.land b 7 = b mod 8.
Proof. intros b Hb. change 7 with (Z.ones 3). rewrite Z.land_ones by lia. reflexivity. Qed.

Lemma wdA_land255 : forall b, 0 <= b < 256 -> Z.land b 255 = b.
Proof. intros b Hb. change 255 with (Z.ones 8). rewrite Z.land_ones by lia. apply Z.mod_small. change (2 ^ 8) with 256. lia. Qed.
