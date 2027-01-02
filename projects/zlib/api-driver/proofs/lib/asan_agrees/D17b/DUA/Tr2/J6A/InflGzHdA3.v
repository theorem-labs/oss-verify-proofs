(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    from InflGzHdA3.v (md5                                 ), numerals remapped      =      *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflGzHdA3.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* ASan inflate(), H2 (              ,           ): HEAD's machine walks, part 3: the zlib header check (+0x1ee0):
(* reloc_lits: moved to the unpatched link (         ) *)
(* reloc_lits: moved to the unpatched link (        ) *)
(* U6 stage: an earlier reloc pass's marker retired here (         ) *)
   wrap & 1 = 0 goes to the bad-header path (+0x1f18); else ((hold & 255) << 8) + (hold >> 8) times the inverse of 31,
   compared (bltu) with the magic bound read from the image's read-only data (auipc at +0x1ef4, ld 1384:         on S17), goes to the
   method check (+0x2e10) when 31 divides it and to the bad-header path when not. The same instruction sequence as U's,
   so U's pure lemmas (J6U/InflA_Head3a hx, InflA_Head3b hx_exec / inv31_exec / mod31_magic) close it. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require IbCtx6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.J6U Require InflA_Head3a InflA_Head3b.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Tab1a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflGzHdA2.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].

(** the magic bound in the image's read-only data *)
Definition IA_MOD31 : Z := AddrA.a_inflate_5.   (*     (             ): AddrA's name for the .rodata datum inflate loads for its mod-31 step (AddrA: bytes 11 42 08 21 84 10 42 08 = MOD31_MAGICA, little-endian; a parse-only notation, so the same term); the 11-15 text wrote the address as a decimal literal *)
Definition MOD31_MAGICA : Z := 595056260442243601.
Lemma ia_mod31_chk : chk_rom s6a_segs IA_MOD31 (tab64_byte (fun _ => MOD31_MAGICA)) (8 * 1) = true.
Proof. vm_compute. reflexivity. Qed.
Lemma ia_mod31_cell : forall mem, IbCtx6a.roda_clear mem -> cell s6a_segs mem IA_MOD31 8 MOD31_MAGICA.
Proof.
  intros mem HM.
  pose proof (tab_cell8 s6a_segs mem IA_MOD31 (fun _ => MOD31_MAGICA) 1 0 ia_mod31_chk) as C.
  rewrite Z.mul_0_r, Z.add_0_r in C. apply C; try (unfold IA_MOD31; lia).
  intros x Hx. apply HM. unfold IA_MOD31, IbCtx6a.RODA_LO, IbCtx6a.RODA_HI in *. cbn in *. lia.
Qed.

(** the machine's test is the model's 31-divisibility (U's lemmas: hx_exec, inv31_exec, mod31_magic) *)
Lemma ihd_m31 : forall hold, 0 <= hold < 2 ^ 64 ->
  ((((hold * 2 ^ 56) mod 2 ^ 64 / 2 ^ 48 + hold / 2 ^ 8) * -38083600668303590433) mod 2 ^ 64 < 595056260442243601
   <-> InflA_Head3a.InflA_Head1.hx hold mod 31 = 0).
Proof.
  intros hold Hh. rewrite (InflA_Head3b.InflA_Head2.hx_exec hold ltac:(lia)).
  change (-38083600668303590433) with InflA_Head3b.InflA_Head2.INV31X. rewrite InflA_Head3b.InflA_Head2.inv31_exec.
  assert (Bx : 0 <= InflA_Head3a.InflA_Head1.hx hold < 2 ^ 64).
  { unfold InflA_Head3a.InflA_Head1.hx. pose proof (Z.mod_pos_bound hold (2 ^ 8) ltac:(lia)).
    assert (0 <= hold / 2 ^ 8 < 2 ^ 56) by (split; [apply Z.div_pos; lia| apply Z.div_lt_upper_bound; lia]). lia. }
  pose proof (InflA_Head3b.InflA_Head2.mod31_magic _ Bx) as Mg.
  change InflRod6.MOD31_MAGIC with 595056260442243601 in Mg.
  destruct (Z.ltb_spec ((InflA_Head3a.InflA_Head1.hx hold * InflA_Head3b.InflA_Head2.INV31) mod 2 ^ 64) 595056260442243601);
    destruct (Z.eqb_spec (InflA_Head3a.InflA_Head1.hx hold mod 31) 0); try discriminate Mg; split; intros; try assumption; lia.
Qed.

Local Ltac rom_rd C := exists (Z_to_le_bytes 8 595056260442243601); split; [exact C| vm_compute; reflexivity].

Definition ihd_BH : Z := (addr! (AddrA.f_inflate + 0x1ea4)).
Definition ihd_M : Z := (addr! (AddrA.f_inflate + 0x2d58)).
Definition ihdBH_C : cfg := CFG [] [] [] [ihd_BH] [].
Definition ihdM_C : cfg := CFG [] [] [] [ihd_M] [].

Section Z1.
  Variables (M : word -> option byte) (R : bvmap 5 word) (wrap hold : Z).
  Hypothesis H12 : getr R 12 = zw wrap.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis Hw : 0 < wrap < 8.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Mrod : IbCtx6a.roda_clear M.
  Variable RNG : footprint.
  Hypothesis FpI : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).   (*     (             ): the 11-15 literal pair was the whole image; named as the D6A texts *)

  (** wrap & 1 = 0: to the bad-header path *)
  Lemma ihd_z1_w : Z.land wrap 1 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_Z1) M s6a_rom) (mkst R' (zw ihd_BH) M s6a_rom)
      /\ (forall q, reg_in q [12]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H1. assert (W1 : wrap mod 2 ^ 1 = 0) by (rewrite <- Z.land_ones by lia; exact H1). unfold ihd_Z1, ihd_BH.
    symexF s6a_segs ihdBH_C 20%nat [true] (@nil (option expr)) [(12, EVar 32%nat); (20, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)] NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1e6c))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z1W" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-Z1W" T end; fail]|].
    fr_done Hfr.
  Qed.

  Local Ltac pre :=
    pose proof (ia_mod31_cell M Mrod) as Crod; unfold IA_MOD31, MOD31_MAGICA in Crod;
    pose proof (InflA_Head3b.InflA_Head2.hx_exec hold ltac:(lia)) as Ex.

  (** 31 divides it: to the method check *)
  Lemma ihd_z1_ok : Z.land wrap 1 <> 0 -> InflA_Head3a.InflA_Head1.hx hold mod 31 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_Z1) M s6a_rom) (mkst R' (zw ihd_M) M s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13; 14]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H1 Hd. assert (W1 : wrap mod 2 ^ 1 <> 0) by (rewrite <- Z.land_ones by lia; exact H1). pre. unfold ihd_Z1, ihd_M.
    symexF s6a_segs ihdM_C 30%nat [false; true] [RVal (ELit 595056260442243601)]
      [(12, EVar 32%nat); (20, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)] NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1e6c))) M s6a_rom) R' HR Hfr Hms.
    all: try rom_rd Crod.
    all: try (apply (proj2 (ihd_m31 hold ltac:(lia))); exact Hd).
    all: try (let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try (apply Z.nlt_ge; let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z1OK" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-Z1OK" T end; fail]|].
    fr_done Hfr.
  Qed.

  (** 31 does not divide it: to the bad-header path *)
  Lemma ihd_z1_bad : Z.land wrap 1 <> 0 -> InflA_Head3a.InflA_Head1.hx hold mod 31 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ihd_Z1) M s6a_rom) (mkst R' (zw ihd_BH) M s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13; 14]%bv = false -> getr R' q = getr R q).
  Proof.
    intros H1 Hd. assert (W1 : wrap mod 2 ^ 1 <> 0) by (rewrite <- Z.land_ones by lia; exact H1). pre. unfold ihd_Z1, ihd_BH.
    symexF s6a_segs ihdBH_C 30%nat [false; false] [RVal (ELit 595056260442243601)]
      [(12, EVar 32%nat); (20, EVar 33%nat)]
      [(32%nat, 8); (33%nat, 2^64)] NoRegions [wrap; hold] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1e6c))) M s6a_rom) R' HR Hfr Hms.
    all: try rom_rd Crod.
    all: try (apply (proj2 (ihd_m31 hold ltac:(lia))); exact Hd).
    all: try (let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try (apply Z.nlt_ge; let X := fresh in intro X; apply (proj1 (ihd_m31 hold ltac:(lia))) in X; contradiction).
    all: try side.
    all: try symexF_acc.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-Z1BAD" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-Z1BAD" T end; fail]|].
    fr_done Hfr.
  Qed.
End Z1.
End FXG.
