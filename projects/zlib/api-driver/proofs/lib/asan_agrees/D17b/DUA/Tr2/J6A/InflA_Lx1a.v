(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Lx1a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G5's distance half (       ,           ;          ): LENEXT's code (g-residue's             ;
   InflA_LenXa's hand-over points), machine level, in InflA_De1a's form. LEN's op dispatch stores extra and mode, loads
   t0 := &back and jumps to +0x604 (a3 = extra <> 0) or +0x3428 (extra = 0):
   - ilx_entry: the arm (+0x5dc) does the same from the state: a3 := extra, t0 := &back, on to +0x604 or +0x3428;
   - ilx_skip / ilx_head: +0x604, to the body (+0x1c98) when bits >= extra with a4 = next, a2 = have, a5 = bits, else
     to the pull loop's head (+0x61c) with a1 = a6 = next, a5 = bits, a2 = have (copies: s5 / s3 / s8 keep the entry's);
   - ilx_dry: have = 0 at the head: +0x4a10, InflA_De1a.ide_dry's code, to pca_leave;
   - ilx_step_h / ilx_step_e: one byte from the head (InflA_De1a's turn with a2 / a3 swapped), back to the head or on
     to the body;
   - ilx_body: length += hold & mask(extra), back += extra, hold >>= extra, bits -= extra, then +0x3434: was := length,
     mode := DIST, s5 := a4, s8 := a2, on into DIST's code (+0x3478);
   - ilx_ztail: +0x3428: a4 := s5, a2 := s8, a7 := &was, then +0x3434 as above. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_De1a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import SymSplitF6a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(*     (         ,          's InflA_En2a method): symexF's access goals first by the rng fact of the address's own
   base, lia over that fact alone (the engine's path tries every rng fact with lia over the whole context). A shadow_of
   address is rewritten to P / 2 ^ 3 + c first (IbFp6a's form). When nothing fits, symexF_acc's own path runs as before. *)
Local Ltac acc_own :=
  lazymatch goal with
  | |- acc_in ?RNG (zw ?E, ?n) =>
      first
        [ match goal with
          | H : rng RNG ?lo ?len |- _ =>
              first [ constr_eq E lo | lazymatch E with lo + _ => idtac end ];
              eapply (rng_acc_litZ RNG lo len E n); [exact H | reflexivity | clear - H; lia | clear - H; lia]
          end
        | match goal with
          | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
              lazymatch E with P / 2 ^ 3 + _ => idtac | (P + _) / 2 ^ 3 + _ => idtac end;
              eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n);
                [exact H | reflexivity | clear - H; lia | clear - H; Z.div_mod_to_equations; lia]
          end ]
  end.
Local Ltac symexF_acc_hook0 ::=
  first [ lazymatch goal with
          | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; first [ acc_own | symexF_acc_div ]
          end
        | acc_own ].

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac regv HR r :=
  let Q := fresh "Q" in
  symex_reg HR r as Q; rewrite Q; first [reflexivity | f_equal; rewrite ?szwrap32_small, ?szwrap64_small by lia; lia].
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?szwrap64_small in Hms by lia;
  lazymatch type of Hms with ?T => lazymatch goal with |- T => exact Hms | |- _ => idtac "HMS" T; fail end end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.

Definition ilx_X : Z := (addr! (AddrA.f_inflate + 0x608)).    (* NEEDBITS(extra) (InflA_LenS5a.ials_X) *)
Definition ilx_H : Z := (addr! (AddrA.f_inflate + 0x620)).    (* the pull loop's head *)
Definition ilx_B : Z := (addr! (AddrA.f_inflate + 0x1d38)).   (* the body *)
Definition ilx_Z : Z := (addr! (AddrA.f_inflate + 0x3364)).   (* the tail, extra = 0 (InflA_LenS5a.ials_X0) *)
Definition ilx_D : Z := (addr! (AddrA.f_inflate + 0x33b4)).   (* DIST's code *)
Definition ilxX_C : cfg := CFG [] [] [] [ilx_H; ilx_B] [].
Definition ilxD_C : cfg := CFG [] [] [] [ilx_D] [].
Definition ilxL_C : cfg := CFG [] [] [] [pca_leave] [].

Lemma ilx_D_eq : ilx_D = pca_arm DIST.
Proof. vm_compute. reflexivity. Qed.

Definition ilx_A : Z := (addr! (AddrA.f_inflate + 0x5e0)).    (* the arm *)
Definition ilxA_C : cfg := CFG [] [] [] [ilx_X; ilx_Z] [].
Lemma ilx_A_eq : ilx_A = pca_arm LENEXT.
Proof. vm_compute. reflexivity. Qed.

(** the arm (+0x5dc): a3 := extra (frame 200 = &extra, its shadow checked), t0 := &back (frame 248), then +0x604 when
    extra <> 0, else +0x3428 *)
Section AEntry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S ext : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hext : 0 <= ext < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C200 : cell s6a_segs M (FA + 216) 8 (S + 116).
  Hypothesis C248 : cell s6a_segs M (FA + 240) 8 (S + 7164).
  Hypothesis CEX : cell s6a_segs M (S + 116) 4 ext.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma ilx_entry : forall nz : bool, (if nz then ext <> 0 else ext = 0) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ilx_A) M s6a_rom) (mkst R' (zw (if nz then ilx_X else ilx_Z)) M s6a_rom)
      /\ getr R' 13 = zw ext /\ getr R' 5 = zw (S + 7164)
      /\ (forall q, reg_in q [5; 11; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 HFA HS Hext DSF AmF AmS ZS C200 C248 CEX Rf Rs Rsh.
    intros nz Hnz.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ilx_A. symex_pc_lit.
    destruct nz; unfold ilx_X, ilx_Z; symex_pc_lit.
    - symF_open s6a_segs ilxA_C 10%nat [true; true] [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^48)]
        NoRegions [FA; S + 116; ext; S + 7164] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x5e0))) M s6a_rom) R' HR Hfr Hms.
      6: symF_ob_acc.
      5: symF_ob_sok.
      4: symF_ob_fb.
      3: symF_ob_vb.
      2: symF_ob_pins.
      1: symF_ob_sc.
      all: try sh_rd.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ILXA1" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (13%bv : reg)|]. split; [regv HR (5%bv : reg)|].
      fr_done Hfr.
    - symF_open s6a_segs ilxA_C 10%nat [true; false] [RVal (EVar 33%nat); RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 35%nat)]
        [(9, EVar 32%nat); (21, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^31); (35%nat, 2^48)]
        NoRegions [FA; S + 116; ext; S + 7164] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrA.f_inflate + 0x5e0))) M s6a_rom) R' HR Hfr Hms.
      6: symF_ob_acc.
      5: symF_ob_sok.
      4: symF_ob_fb.
      3: symF_ob_vb.
      2: symF_ob_pins.
      1: symF_ob_sc.
      all: try sh_rd.
      all: try side.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ILXA0" G end.
      exists R'. split; [hms Hms|].
      split; [regv HR (13%bv : reg)|]. split; [regv HR (5%bv : reg)|].
      fr_done Hfr.
  Qed.
End AEntry.

(** +0x604: a3 = extra; s5 = next, s3 = bits, s8 = have *)
Section Entry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (nx have bits ext : Z).
  Variable RNG : footprint.
  Hypothesis H13 : getr R 13 = zw ext.
  Hypothesis H19 : getr R 19 = zw bits.
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis Hext : 0 <= ext <= 15.
  Hypothesis Hbits : 0 <= bits < 64.
  Hypothesis Hnx : 0 <= nx < 2 ^ 64.
  Hypothesis Hhave : 0 <= have < 2 ^ 31.

  Local Ltac entry_run brs :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    (*            1.4: +0x608 is bltu s3,a3 (bits < extra jumps to the pull loop), so the branch list is the
       caller's: [false] to the body, [true] to the head (the old text ran [false] for both) *)
    symexF s6a_segs ilxX_C 10%nat brs (@nil (option expr))
      [(13, EVar 32%nat); (19, EVar 33%nat); (26, EVar 34%nat); (27, EVar 35%nat)]
      [(32%nat, 16); (33%nat, 64); (34%nat, 2^64); (35%nat, 2^31)]
      NoRegions [ext; bits; nx; have] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x608))) M s6a_rom) R' HR Hfr Hms;
    try side.

  (** bits >= extra: to the body with a4 = next, a2 = have, a5 = bits *)
  Lemma ilx_skip : ext <= bits ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ilx_X) M s6a_rom) (mkst R' (zw ilx_B) M s6a_rom)
      /\ getr R' 14 = zw nx /\ getr R' 12 = zw have /\ getr R' 15 = zw bits
      /\ (forall q, reg_in q [12; 14; 15]%bv = false -> getr R' q = getr R q).
  Proof using H13 H19 H21 H24 Hext Hbits Hnx Hhave.
    intros GE. unfold ilx_X, ilx_B. symex_pc_lit.
    entry_run [false].
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ILXS" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (14%bv : reg)|]. split; [regv HR (12%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    fr_done Hfr.
  Qed.

  (** bits < extra: to the pull loop's head with a1 = a6 = next, a5 = bits, a2 = have *)
  Lemma ilx_head : bits < ext ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ilx_X) M s6a_rom) (mkst R' (zw ilx_H) M s6a_rom)
      /\ getr R' 11 = zw nx /\ getr R' 16 = zw nx /\ getr R' 15 = zw bits /\ getr R' 12 = zw have
      /\ (forall q, reg_in q [11; 12; 15; 16]%bv = false -> getr R' q = getr R q).
  Proof using H13 H19 H21 H24 Hext Hbits Hnx Hhave.
    intros LT. unfold ilx_X, ilx_H. symex_pc_lit.
    entry_run [true].
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ILXH" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (11%bv : reg)|]. split; [regv HR (16%bv : reg)|]. split; [regv HR (15%bv : reg)|].
    split; [regv HR (12%bv : reg)|].
    fr_done Hfr.
  Qed.
End Entry.

(** have = 0 at the head: InflA_De1a.ide_dry's code (+0x4a10) *)
Section Dry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP nx0 bits0 have0 retu : Z).
  Variable RNG : footprint.
  Hypothesis H12 : getr R 12 = zw 0.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H19 : getr R 19 = zw bits0.
  Hypothesis H21 : getr R 26 = zw nx0.
  Hypothesis H24 : getr R 27 = zw have0.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZ : 0 < ZP < 2 ^ 47.
  Hypothesis Hb : 0 <= bits0 < 64.
  Hypothesis Hh : 0 <= have0 < 2 ^ 31.
  Hypothesis Hnx : 0 <= nx0 /\ nx0 + have0 < 2 ^ 63.
  Hypothesis Hret : 0 <= retu < 2 ^ 64.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis C296 : cell s6a_segs M (FA + 288) 8 retu.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 ((ZP + 24) / 2 ^ 3 + 2147450880).
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Lemma ilx_dry :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ilx_H) M s6a_rom) (mkst R' (zw pca_leave) M s6a_rom)
      /\ getr R' 19 = zw (bits0 + 8 * have0) /\ getr R' 26 = zw (nx0 + have0) /\ getr R' 27 = zw 0
      /\ getr R' 23 = zw retu /\ (forall q, reg_in q [11; 19; 26; 27; 23]%bv = false -> getr R' q = getr R q).
  Proof using H12 H9 H19 H21 H24 H25 HFA HZ Hb Hh Hnx Hret AmF AmZ ZZ C296 C368 Rf Rz Rzsh.
    assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold ilx_H, pca_leave. symex_pc_lit.
    symF_open s6a_segs ilxL_C 20%nat [false; true]
      [RVal (EVar 37%nat); RVal (EAdd (EVar 38%nat) (ELit 2147450880)); RVal (ELit 0)]
      [(12, ELit 0); (9, EVar 32%nat); (19, EVar 33%nat); (26, EVar 34%nat); (27, EVar 35%nat);
       (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 64); (34%nat, 2^63); (35%nat, 2^31); (36%nat, 1); (37%nat, 2^64); (38%nat, 2^57)]
      NoRegions [FA; bits0; nx0; have0; 0; retu; (ZP + 24) / 2 ^ 3] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x620))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ILXD" G end.
    exists R'. split; [hms Hms|].
    split; [regv HR (19%bv : reg)|]. split; [regv HR (26%bv : reg)|]. split; [regv HR (27%bv : reg)|].
    split; [regv HR (23%bv : reg)|].
    fr_done Hfr.
  Qed.
End Dry.

(** one byte from the head: next x lies in an input range [P, P + L) with shz shadow; a2 = have, a3 = extra *)
Section Step.
  Variables (M : word -> option byte) (R : bvmap 5 word) (x hold bits have ext b P L : Z).
  Variable RNG : footprint.
  Hypothesis H11 : getr R 11 = zw x.
  Hypothesis H16 : getr R 16 = zw x.
  Hypothesis H15 : getr R 15 = zw bits.
  Hypothesis H12 : getr R 12 = zw have.
  Hypothesis H13 : getr R 13 = zw ext.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis Hh : 0 <= hold < 2 ^ bits.
  Hypothesis Hb : 0 <= bits.
  Hypothesis Hbe : bits < ext <= 15.
  Hypothesis Hhv : 0 < have < 2 ^ 31.
  Hypothesis Hbb : 0 <= b < 256.
  Hypothesis HP : 0 <= P.
  Hypothesis HL : 0 < L.
  Hypothesis HPL : P + L <= 2 ^ 47.
  Hypothesis Hx : P <= x < P + L.
  Hypothesis AmP : LayoutA.amem_rng P L.
  Hypothesis Zp : shz s6a_segs M P L.
  Hypothesis Cb : cell s6a_segs M x 1 b.
  Hypothesis FpP : rng RNG P L.
  Hypothesis FpPs : rng RNG (P / 2 ^ 3 + 2147450880) ((P + L - 1) / 2 ^ 3 - P / 2 ^ 3 + 1).

  Local Ltac pre :=
    pose proof (shadow_of_range x ltac:(lia)) as Rx; rewrite shadow_of_div in Rx;
    pose proof (Z.pow_pos_nonneg 2 bits ltac:(lia)) as P0;
    pose proof (Z.pow_le_mono_r 2 bits 15 ltac:(lia) ltac:(lia)) as P15.

  Local Ltac post HR Hfr :=
    split; [regv HR (11%bv : reg)|]; split; [regv HR (16%bv : reg)|]; split; [regv HR (14%bv : reg)|];
    split; [regv HR (15%bv : reg)|]; split; [regv HR (12%bv : reg)|];
    split; [let A := fresh "A" in symex_reg HR (20%bv : reg) as A; rewrite A;
            first [reflexivity | f_equal; rewrite ?zalu_sll_small by nia; lia
                  | match goal with |- ?G => idtac "G26" G end; fail]|];
    fr_done Hfr.

  Local Ltac step_run brs rds k :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs ilxX_C 30%nat brs rds
      [(11, EVar 32%nat); (16, EVar 32%nat); (15, EVar 34%nat); (12, EVar 35%nat); (13, EVar 37%nat);
       (20, EVar 33%nat); (21, ELit 2147450880)]
      [(32%nat, 2^47); (33%nat, 2^15); (34%nat, 15); (35%nat, 2^31); (36%nat, 256); (37%nat, 16); (38%nat, 8)]
      NoRegions [x; hold; bits; have; b; ext; k] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x620))) M s6a_rom) R' HR Hfr Hms.

  (** bits + 8 < extra: back to the head *)
  Lemma ilx_step_h : bits + 8 < ext ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ilx_H) M s6a_rom) (mkst R' (zw ilx_H) M s6a_rom)
      /\ getr R' 11 = zw (x + 1) /\ getr R' 16 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ getr R' 15 = zw (bits + 8) /\ getr R' 12 = zw (have - 1) /\ getr R' 20 = zw (hold + b * 2 ^ bits)
      /\ (forall q, reg_in q [11; 12; 14; 15; 16; 17; 20]%bv = false -> getr R' q = getr R q).
  Proof using H11 H16 H15 H12 H13 H26 H25 Hh Hb Hbe Hhv Hbb HP HL HPL Hx AmP Zp Cb FpP FpPs.
    intros Hb8. pre. unfold ilx_H. symex_pc_lit.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - step_run [true; false; true] [RVal (ELit 0); RVal (EVar 36%nat)] 0.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ILXH0" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      step_run [true; true; true; true] [RVal (EVar 38%nat); RVal (EVar 36%nat)] k.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ILXH1" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
  Qed.

  (** extra <= bits + 8: on to the body *)
  Lemma ilx_step_e : ext <= bits + 8 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw ilx_H) M s6a_rom) (mkst R' (zw ilx_B) M s6a_rom)
      /\ getr R' 11 = zw (x + 1) /\ getr R' 16 = zw (x + 1) /\ getr R' 14 = zw (x + 1)
      /\ getr R' 15 = zw (bits + 8) /\ getr R' 12 = zw (have - 1) /\ getr R' 20 = zw (hold + b * 2 ^ bits)
      /\ (forall q, reg_in q [11; 12; 14; 15; 16; 17; 20]%bv = false -> getr R' q = getr R q).
  Proof using H11 H16 H15 H12 H13 H26 H25 Hh Hb Hbe Hhv Hbb HP HL HPL Hx AmP Zp Cb FpP FpPs.
    intros Hb8. pre. unfold ilx_H, ilx_B. symex_pc_lit.
    destruct (sh_byte s6a_segs M P L x Zp HP HL ltac:(lia) Hx) as (k & Hk & Hok & Rk).
    destruct (Z.eq_dec k 0) as [-> | Hk0].
    - step_run [true; false; false] [RVal (ELit 0); RVal (EVar 36%nat)] 0.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ILXE0" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
    - pose proof (addr_slow1 x k ltac:(lia) Hok Hk0) as (Hs1 & Hs2).
      step_run [true; true; true; false] [RVal (EVar 38%nat); RVal (EVar 36%nat)] k.
      all: try exact Rk.
      all: try sh_sep.
      all: try side.
      all: try symexF_acc.
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ILXE1" G end.
      exists R'. split; [hms Hms|]. post HR Hfr.
  Qed.
End Step.

(** the end (+0x3434, both paths): was := length (re-read), mode := DIST, s5 := a4, s8 := a2; a7 = &was *)
Section Body.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S nx have bits hold ext len bku : Z).
  Variable RNG : footprint.
  Hypothesis H14 : getr R 14 = zw nx.
  Hypothesis H12 : getr R 12 = zw have.
  Hypothesis H15 : getr R 15 = zw bits.
  Hypothesis H13 : getr R 13 = zw ext.
  Hypothesis H26 : getr R 20 = zw hold.
  Hypothesis H5 : getr R 5 = zw (S + 7164).
  Hypothesis H28 : getr R 31 = zw (S + 108).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hext : 1 <= ext <= 15.
  Hypothesis Hbits : ext <= bits < 64.
  Hypothesis Hhold : 0 <= hold < 2 ^ 64.
  Hypothesis Hlen : 0 <= len /\ len + 2 ^ ext <= 2 ^ 31.
  Hypothesis Hback : 0 <= bku < 2 ^ 32.
  Hypothesis Hnx : 0 <= nx < 2 ^ 64.
  Hypothesis Hhave : 0 <= have < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C64 : cell s6a_segs M (FA + 64) 8 (S + 7168).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis C504 : cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).
  Hypothesis CL : cell s6a_segs M (S + 108) 4 len.
  Hypothesis CBK : cell s6a_segs M (S + 7164) 4 bku.
  Hypothesis W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis W7148 : forall x : word, S + 7164 <= bv_unsigned x < S + 7168 -> M x <> None.
  Hypothesis W7152 : forall x : word, S + 7168 <= bv_unsigned x < S + 7172 -> M x <> None.   (*             range end moved with its start *)
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Definition lx_body_mem : word -> option BvBase.byte :=
    wbytes (wbytes (wbytes (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (len + hold mod 2 ^ ext)))
                           (zw (S + 7164)) (Z_to_le_bytes 4 (szwrap 32 bku + ext)))
                   (zw (S + 7168)) (Z_to_le_bytes 4 (len + hold mod 2 ^ ext)))
           (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -7)).

  (** the body (+0x1c98): a3 = extra <= a5 = bits, s10 = hold, a4 = next, a2 = have, t0 = &back *)
  Lemma ilx_body :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ilx_B) M s6a_rom) (mkst R' (zw ilx_D) lx_body_mem s6a_rom)
      /\ getr R' 20 = zw (hold / 2 ^ ext) /\ getr R' 19 = zw (bits - ext) /\ getr R' 26 = zw nx
      /\ getr R' 27 = zw have
      /\ (forall q, reg_in q [11; 13; 16; 17; 19; 26; 27; 20]%bv = false -> getr R' q = getr R q).
  Proof using H14 H12 H15 H13 H26 H5 H28 H7 H22 H9 H25 HFA HS Hext Hbits Hhold Hlen Hback Hnx Hhave DSF AmF AmS ZS
              C64 C488 C504 CL CBK W92 W7148 W7152 W8 Rf Rs Rsh.
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (C504' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact
      C504).
    pose proof (Z.pow_le_mono_r 2 ext 15 ltac:(lia) ltac:(lia)) as P15.
    pose proof (Z.pow_pos_nonneg 2 ext ltac:(lia)) as P0.
    pose proof (Z.mod_pos_bound hold (2 ^ ext) ltac:(lia)) as Hm.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ilx_B, ilx_D, lx_body_mem. symex_pc_lit.
    symF_open s6a_segs ilxD_C 40%nat [true; true; false; false; false]
      [RVal (EVar 44%nat); RVal (ELit 0); RVal (EVar 45%nat); RVal (ELit 0); RVal (EVar 46%nat); RVal (EVar 47%nat);
       RVal (ELit 0); RVal (ELit 0); RVal (EVar 48%nat)]
      [(14, EVar 32%nat); (12, EVar 33%nat); (15, EVar 34%nat); (13, EVar 35%nat); (20, EVar 36%nat);
       (5, EVar 37%nat); (31, EVar 38%nat); (1, EVar 39%nat); (30, EAdd (EVar 40%nat) (ELit 2147450880));
       (9, EVar 41%nat); (21, ELit 2147450880)]
      [(32%nat, 2^64); (33%nat, 2^31); (34%nat, 64); (35%nat, 16); (36%nat, 2^64); (37%nat, 2^48); (38%nat, 2^48);
       (39%nat, 2^48); (40%nat, 2^57); (41%nat, 2^59); (42%nat, 1); (43%nat, 1); (44%nat, 2^57); (45%nat, 2^31);
       (46%nat, 2^48); (47%nat, 2^32); (48%nat, 2^15)]
      NoRegions [nx; have; bits; ext; hold; S + 7164; S + 108; S + 8; (S + 8) / 2 ^ 3; FA; 0; 0; (S + 108) / 2 ^ 3; len;
                 S + 7168; bku; BAD]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x1d38))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_cut_sok.
    (* sok: 13 conjuncts, sum 2.69 s u (round c6j); ranges of 3 from the last *)
    15-17: symF_go.
    12-14: symF_go.
    9-11: symF_go.
    6-8: symF_go.
    5: symF_go.
    4: symF_ob_fb.
    3: symF_cut_vb.
    (* vb: 34 conjuncts, sum 1.61 s u (round c6j); ranges of 14 from the last *)
    23-36: symF_go.
    9-22: symF_go.
    3-8: symF_go.
    2: symF_ob_pins.
    1: symF_cut_sc.
    (* sc: 26 conjuncts, sum 2.24 s u (round c6j); ranges of 8 from the last *)
    19-26: symF_go.
    11-18: symF_go.
    3-10: symF_go.
    1-2: symF_go.
    (*     (         ): the sweeps one sentence per goal, last first (was try sh_rd / try sh_sep / try sh_sep1 / try side / try (unfold BAD; lia) / try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end): 4.3 s) *)
    19: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    18: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    17: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    16: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    15: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    14: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    13: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    12: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    11: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    10: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    9: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    8: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    7: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    6: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    5: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    4: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    3: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    2: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    1: (try sh_rd; try sh_sep; try sh_sep1; try side; try (unfold BAD; lia); try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end)).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ILXB" G end.
    rewrite ?ide_land_negmask in Hms by lia.
    rewrite (szwrap32_small (len + hold mod 2 ^ ext)) in Hms by lia.
    exists R'. split; [hms Hms|].
    split; [let Q := fresh "Q" in symex_reg HR (20%bv : reg) as Q; rewrite Q, zalu_srl_small by lia; reflexivity|].
    split; [regv HR (19%bv : reg)|]. split; [regv HR (26%bv : reg)|].
    split; [regv HR (27%bv : reg)|].
    fr_done Hfr.
  Qed.
End Body.

(** the tail when extra = 0 (+0x3428): s5 = next, s8 = have *)
Section ZTail.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S nx have len : Z).
  Variable RNG : footprint.
  Hypothesis H21 : getr R 26 = zw nx.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H28 : getr R 31 = zw (S + 108).
  Hypothesis H7 : getr R 1 = zw (S + 8).
  Hypothesis H22 : getr R 30 = zw ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw 2147450880.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hlen : 0 <= len < 2 ^ 31.
  Hypothesis Hnx : 0 <= nx < 2 ^ 64.
  Hypothesis Hhave : 0 <= have < 2 ^ 31.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C64 : cell s6a_segs M (FA + 64) 8 (S + 7168).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  Hypothesis C504 : cell s6a_segs M (FA + 488) 8 (Z.shiftr (S + 108) 3).
  Hypothesis CL : cell s6a_segs M (S + 108) 4 len.
  Hypothesis W7152 : forall x : word, S + 7168 <= bv_unsigned x < S + 7172 -> M x <> None.   (*             range end moved with its start *)
  Hypothesis W8 : forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Definition lx_ztail_mem : word -> option BvBase.byte :=
    wbytes (wbytes M (zw (S + 7168)) (Z_to_le_bytes 4 len)) (zw (S + 8)) (Z_to_le_bytes 4 (BAD + -7)).

  Lemma ilx_ztail :
    exists R', mstepsF s6a_segs RNG (mkst R (zw ilx_Z) M s6a_rom) (mkst R' (zw ilx_D) lx_ztail_mem s6a_rom)
      /\ getr R' 26 = zw nx /\ getr R' 27 = zw have
      /\ (forall q, reg_in q [11; 12; 13; 14; 17; 26; 27]%bv = false -> getr R' q = getr R q).
  Proof using H21 H24 H28 H7 H22 H9 H25 HFA HS Hlen Hnx Hhave DSF AmF AmS ZS C64 C488 C504 CL W7152 W8 Rf Rs Rsh.
    assert (B8 : 0 <= (S + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    assert (C504' : cell s6a_segs M (FA + 488) 8 ((S + 108) / 2 ^ 3)) by (rewrite <- Z.shiftr_div_pow2 by lia; exact
      C504).
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ilx_Z, ilx_D, lx_ztail_mem. symex_pc_lit.
    symF_open s6a_segs ilxD_C 30%nat [false; false; false]
      [RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (ELit 0); RVal (EVar 42%nat)]
      [(26, EVar 32%nat); (27, EVar 33%nat); (31, EVar 34%nat); (1, EVar 35%nat);
       (30, EAdd (EVar 36%nat) (ELit 2147450880)); (9, EVar 37%nat); (21, ELit 2147450880)]
      [(32%nat, 2^64); (33%nat, 2^31); (34%nat, 2^48); (35%nat, 2^48); (36%nat, 2^57); (37%nat, 2^59); (38%nat, 1);
       (39%nat, 2^48); (40%nat, 2^57); (41%nat, 2^31); (42%nat, 2^15)]
      NoRegions [nx; have; S + 108; S + 8; (S + 8) / 2 ^ 3; FA; 0; S + 7168; (S + 108) / 2 ^ 3; len; BAD]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x3364))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try (unfold BAD; lia).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-ILXZ" G end.
    rewrite ?szwrap32_small in Hms by lia.
    exists R'. split; [hms Hms|].
    split; [regv HR (26%bv : reg)|]. split; [regv HR (27%bv : reg)|].
    fr_done Hfr.
  Qed.
End ZTail.
End FXG.
