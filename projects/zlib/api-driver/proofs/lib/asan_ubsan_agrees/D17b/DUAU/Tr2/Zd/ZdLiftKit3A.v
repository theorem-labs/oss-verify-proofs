(*            (shared C5               , rules                ):                               ,                 11-15 text                                (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*        (          ; NEW): ZdLiftKit3A, three general lemmas the ASan deflate lifts (ZdGetDictA1, ZdPrimeA1,
   ZdPrimeA3) cited from DUA/Zi/A_updwinF, copied word for word (with the one helper rt_cellsA_eq_on uses) into a
   text that is not a walk: A_updwinF is inflate's updatewindow walk, so those lifts waited behind it. A_updwinF
   keeps its copies. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem Fpu.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import Tac Image ZBridge Walk Arr RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require Import DAUImg. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require RtCellsA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require CalleeF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require MemRel.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.DUA.Zd Require ZdEnvA.   (*         the Ltac environment (load-time `Ltac X ::=` settings) *)
Import ListNotations.
Open Scope Z_scope.

(* ---- from DUA/Zi/A_updwinF ---- *)

Lemma zx32_lit : forall x, 0 <= x < 2^32 -> zx32 (Z_to_bv 64 x) = Z_to_bv 64 x.
Proof. intros x Hx. unfold zx32. rewrite unsigned_lit by lia. rewrite Z.mod_small by lia. reflexivity. Qed.
Lemma swrap32_small : forall x, -2^31 <= x < 2^31 -> bv_swrap 32 x = x.
Proof.
  intros x Hx. unfold bv_swrap, bv_wrap, bv_half_modulus, bv_modulus.
  change (2 ^ Z.of_N 32) with 4294967296. change (4294967296 / 2) with 2147483648.
  rewrite Z.mod_small by lia. lia.
Qed.

(** rw_cells read only the bytes they cover (D6A/DeflKitA6a.rw_cells_eq_on, over psegs) *)
Lemma rw_cells_eq_onA : forall (m m' : word -> option byte) A cs,
  rw_cells psegs m A cs ->
  (forall x : word, A <= bv_unsigned x < A + Z.of_nat (cells_size cs) -> m' x = m x) ->
  rw_cells psegs m' A cs.
Proof.
  intros m m' A cs [[Hwf (Ha & Hl & Hb)] (Ha' & Hl' & Hw)] E.
  rewrite cells_bytes_length in Hl, Hb by exact Hwf.
  split; [split; [exact Hwf|] | ].
  - split; [lia|]. split; [rewrite cells_bytes_length by exact Hwf; lia|].
    intros i Hi. rewrite cells_bytes_length in Hi by exact Hwf. rewrite <- (Hb i Hi).
    unfold mrd. rewrite E; [reflexivity|]. rewrite wa_unsigned by lia. lia.
  - split; [lia|]. split; [lia|]. intros i Hi. unfold wview. rewrite E.
    + exact (Hw i Hi).
    + rewrite wa_unsigned by lia. lia.
Qed.

(** the runtime cells (D6A/RtCellsA) all lie in the image: a change outside it keeps them (DeflKitA6a.rt_cellsA_agree,
    without the deflate kit) *)
Lemma rt_cellsA_eq_on : forall (m m' : word -> option byte),
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m ->
  (forall x : word, AddrAU.img_lo <= bv_unsigned x < AddrAU.img_hi -> m' x = m x) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA m'.
Proof.
  intros m m' (SB & UA & UG & RT & LY) NI.
  set (Fo := [(0, AddrAU.img_lo); (AddrAU.img_hi, 2 ^ 64)]).
  assert (Hag : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.agree_out Fo m m').
  { intros x Hx. apply NI. pose proof (bv_unsigned_in_range 64 x) as HB. unfold bv_modulus in HB.
    change (2 ^ Z.of_N 64) with (2 ^ 64) in HB.
    cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges Fo] in Hx. lia. }
  unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_cellsA.
  change OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs with psegs in *.
  split; [|split; [|split; [|split]]].
  - destruct SB as [G V]. split; eapply rw_cells_eq_onA; [exact G | | exact V | ];
      intros x Hx; apply NI; cbn [cells_size csize] in Hx; unfold A_SHGOT, A_SHVAR in *; lia.
  - unfold uar_on in *. eapply rw_cells_eq_onA; [exact UA|].
    intros x Hx; apply NI; cbn [cells_size csize] in Hx; unfold A_UAR in *; lia.
  - eapply rw_cells_eq_onA; [exact UG|].
    intros x Hx; apply NI; cbn [cells_size csize] in Hx;
      unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.A_UARGOT in *; lia.
  - destruct RT as (R1 & R2 & R3 & R4). unfold OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.RtCellsA.rt_asan_mem.
    repeat split; (eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell_agree_out; [exact Hag | | | | eassumption]);
      try (intros x Hx Hin; cbn [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.in_franges Fo] in Hin; lia); cbn; lia.
  - destruct LY as [L1 L2]. split; eapply rw_cells_eq_onA; [exact L1 | | exact L2 | ];
      intros x Hx; apply NI; cbn [cells_size csize] in Hx; lia.
Qed.
