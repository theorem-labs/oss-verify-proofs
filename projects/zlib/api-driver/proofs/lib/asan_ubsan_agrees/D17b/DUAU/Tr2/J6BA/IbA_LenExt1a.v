(*            (shared C5               , rules                ):                                  ,                 11-15 text                               (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* b2 (                ), seat of             ,             the both image's edition of                     (ASan text md5         , first 8), a length code's extra bits, RE-WALKED on the both inflateBack (both listing L124271 .. L124286, + 0x1b10 .. + 0x1b4c, and L124406 .. L124418, + 0x1d2c .. + 0x1d5c). BARE heads. BOTH STATEMENTS ARE RE-STATED (rows:                          , section 1). What differs from the ASan text: (1) the code points: ls_E = + 0x1b10 and dist_S = + 0x1d60 (b3's                      ), lx_D = + 0x1d2c, lx_H = + 0x1b50; (2) lx_entry: op is a1 (x11), bits s5 (x21), the shadow base s7 (x23); the both dispatch reloads NOTHING (no s6 / a2 / s10 reloads, no &distbits in s8): it reads &extra from frame 104 into a0 (x10), puts its shadow address in a2 (x12) and STORES it to the frame cell 264 BEFORE the shadow check (the ASan code: after extra's store, to frame 344), then extra := op & 15 with a1 (x11) = extra; on the way to the NEEDBITS loop (and only there) s2 (x18) := bits (`mv s2,s5`, + 0x1b4c); (3) lx_add: extra is a1 (x11), hold s9 (x25), bits s5 (x21); length's shadow address is read from the frame cell 272 (the symbol's tail stored it) and &length from the cell 408. Other comments are the ASan text's and may name ASan numbers. *)
(* ZIB_A, arm group LEN (g-residue,           ): a length code's extra bits on the dsl ASan image (the head of the ASan
   twin of                's dist_arm, which on P starts after the op tests), in the footprint form:
   - lx_entry: from the op dispatch ls_E with a length op (op != 0, no 32, no 64): extra := op & 15 behind the shadow
     check; extra = 0 goes to the distance code dist_S; else bits >= extra goes to lx_D, else to the NEEDBITS loop
     head lx_H;
   - lx_add: from lx_D (a1 = extra): length's shadow checked, length += BITS(extra), hold >>= extra, bits -= extra, to
     dist_S. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbFp6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require DAUImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP Require Import IbA_LenSp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_DistPre. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA Require Import IbA_LenFast2a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Local Ltac lia_hd :=
  first [ lia
        | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia end
        | match goal with H1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P1, H2 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_LenFast2a.lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac idx := rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_LenSp.ls_idx0_probe, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6BP.IbA_LenSp.ls_idx0_probe' by lia; rewrite ?Z.mod_small by lia.
Local Ltac hms Hms :=
  symex_pc_lit; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small, ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small in Hms by lia;
  lazymatch type of Hms with ?T => first [exact Hms | idtac "HMS" T; fail] end.
Local Ltac bits_side :=
  lazymatch goal with
  | |- Z.land ?o 32 = 0 => assumption
  | |- Z.land ?o 64 = 0 => assumption
  | |- _ => idtac
  end.

Definition lx_D : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1d2c)).   (* the extra bits in hand: add them (`ld a0,272(s1)`) *)
Definition lx_H : Z := (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflateBack + 0x1b50)).   (* NEEDBITS(extra)'s loop head (`bnez s8`) *)
Definition lxE_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.dist_S; lx_D; lx_H] [].
Definition lxS_C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.cfg := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2.CFG [] [] [] [OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.dist_S] [].

(** the outcome of lx_entry: dist_S when extra = 0, lx_D when bits >= extra, lx_H otherwise *)
Definition lx_target (e bits : Z) : Z := if e =? 0 then OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.dist_S else if e <=? bits then lx_D else lx_H.

Section Entry.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S op bits : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw op.
  Hypothesis H21 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis H23 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.SHB.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hop : 0 < op < 256.
  Hypothesis H32 : Z.land op 32 = 0.
  Hypothesis H64 : Z.land op 64 = 0.
  Hypothesis Hb : 0 <= bits < 64.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 504 <= S.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 504.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  Hypothesis C104 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 104) 8 (S + 116).
  Hypothesis W100 : forall x : word, S + 116 <= bv_unsigned x < S + 120 -> M x <> None.
  Hypothesis W264 : forall x : word, FA + 264 <= bv_unsigned x < FA + 272 -> M x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  (* b2, both image: frame 264 := &extra's shadow address FIRST, then extra := op & 15 *)
  Definition lx_mem : word -> option BvBase.byte :=
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (FA + 264)) (Z_to_le_bytes 8 ((S + 116) / 2 ^ 3 + 2147450880))) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 116))
           (Z_to_le_bytes 4 (Z.land op 15)).

  (* THE RUN (L124271 .. L124286): beqz a1 (not taken); and a0,a1,32; bnez (not taken); and a0,a1,64; bnez (not
     taken); ld a0,104(s1) [&extra]; srl a2,a0,3; add a2,a2,s7; sd a2,264(s1); lb a3,0(a2) [0]; bnez (not taken);
     and a1,a1,15; sw a1,0(a0); beqz a1 (extra = 0: taken, to + 0x1d60); bgeu s5,a1 (bits >= extra: taken, to
     + 0x1d2c); mv s2,s5 *)
  Lemma lx_entry :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.ls_E) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (lx_target (Z.land op 15) bits)) lx_mem OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 116)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 116) / 2 ^ 3 + 2147450880)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (Z.land op 15)
      /\ (0 < Z.land op 15 -> bits < Z.land op 15 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 18 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 11; 12; 13; 18]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    assert (He : 0 <= Z.land op 15 <= 15).
    { replace (Z.land op 15) with (op mod 16).
      - pose proof (Z.mod_pos_bound op 16 ltac:(lia)). lia.
      - change 15 with (Z.ones 4). rewrite Z.land_ones by lia. reflexivity. }
    assert (HL15 : Z.land op 15 = op mod 2 ^ 4) by (change 15 with (Z.ones 4); apply Z.land_ones; lia).
    assert (B100 : 0 <= (S + 116) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    pose proof (LayoutA.shadow_apart_or S 7176 FA 504 (S + 116) AmS AmF ltac:(lia)) as F100.
    rewrite shadow_of_div in F100.
    unfold SHB in H23.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold ls_E, lx_target, lx_mem, dist_S, lx_D, lx_H.
    destruct (Z.eq_dec (Z.land op 15) 0) as [E0 | E1];
      [rewrite (proj2 (Z.eqb_eq _ 0) E0) | rewrite (proj2 (Z.eqb_neq _ 0) E1);
                                           destruct (Z_le_gt_dec (Z.land op 15) bits) as [Le | Gt];
                                           [rewrite (proj2 (Z.leb_le (Z.land op 15) bits) Le) | rewrite (proj2 (Z.leb_gt (Z.land op 15) bits) ltac:(lia))]];
      cbv iota; symex_pc_lit.
    - symexF s6a_segs lxE_C 40%nat [false; false; false; false; true]
        [RVal (EVar 35%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (11, EVar 33%nat); (21, EVar 34%nat); (23, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 256); (34%nat, 64); (35%nat, 2^60)]
        NoRegions [FA; op; bits; S + 116] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1b10))) M s6a_rom) R' HR Hfr Hms.
      all: try bits_side.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LX0" G end.
      exists R'. split; [rewrite <- ?HL15 in Hms; rewrite ?E0 in Hms |- *; hms Hms|].
      split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; lia]|].
      split; [intros; exfalso; lia | fr_done Hfr].
    - symexF s6a_segs lxE_C 40%nat [false; false; false; false; false; true]
        [RVal (EVar 35%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (11, EVar 33%nat); (21, EVar 34%nat); (23, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 256); (34%nat, 64); (35%nat, 2^60)]
        NoRegions [FA; op; bits; S + 116] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1b10))) M s6a_rom) R' HR Hfr Hms.
      all: try bits_side.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LXH" G end.
      exists R'. split; [rewrite <- ?HL15 in Hms; hms Hms|].
      split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; lia]|].
      split; [intros; exfalso; lia | fr_done Hfr].
    - symexF s6a_segs lxE_C 40%nat [false; false; false; false; false; false]
        [RVal (EVar 35%nat); RVal (ELit 0)]
        [(9, EVar 32%nat); (11, EVar 33%nat); (21, EVar 34%nat); (23, ELit 2147450880)]
        [(32%nat, 2^59); (33%nat, 256); (34%nat, 64); (35%nat, 2^60)]
        NoRegions [FA; op; bits; S + 116] NoVals F0 F0' RNG
        (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1b10))) M s6a_rom) R' HR Hfr Hms.
      all: try bits_side.
      all: try sh_rd.
      all: try sh_sep.
      all: try sh_sep1.
      all: try side.
      all: try symexF_acc.
      all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
      all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LXM" G end.
      exists R'. split; [rewrite <- ?HL15 in Hms; hms Hms|].
      split; [symex_reg HR (10%bv : reg) as Q; rewrite Q; reflexivity|].
      split; [symex_reg HR (12%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; rewrite Z.shiftr_div_pow2 by lia; lia]|].
      split; [symex_reg HR (11%bv : reg) as Q; rewrite Q; first [reflexivity | f_equal; lia]|].
      split; [intros _ _; symex_reg HR (18%bv : reg) as Q; rewrite Q; reflexivity | fr_done Hfr].
  Qed.
End Entry.

Section Add.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S e hold bits len : Z).
  Variable RNG : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.footprint.
  Hypothesis H9 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 9 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw FA.
  Hypothesis H11 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw e.
  Hypothesis H25 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw hold.
  Hypothesis H21 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw bits.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis He : 1 <= e <= 15.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis Hb : e <= bits < 64.
  Hypothesis Hlen : 0 <= len < 2 ^ 16.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 504 <= S.
  Hypothesis AmF : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng FA 504.
  Hypothesis AmS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.LayoutA.amem_rng S 7176.
  Hypothesis ZS : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.ShadowA.shz0 OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M S 7176.
  (* b2, both image: &length's shadow address from the frame cell 272, &length from the cell 408 *)
  Hypothesis C272 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 272) 8 ((S + 108) / 2 ^ 3 + 2147450880).
  Hypothesis C408 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (FA + 408) 8 (S + 108).
  Hypothesis C92 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.MemRel.cell OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs M (S + 108) 4 len.
  Hypothesis W92 : forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None.
  Hypothesis Rf : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG FA 504.
  Hypothesis Rs : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG S 7176.
  Hypothesis Rsh : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.rng RNG (S / 2 ^ 3 + 2147450880) 897.

  (* THE RUN (L124406 .. L124418): ld a0,272(s1); lb [0]; bnez (not taken); li a0,-1; sllw a0,a0,a1; ld a3,408(s1)
     [&length]; lw a2,0(a3) [len]; not a0,a0; and a0,s9,a0; srl s9,s9,a1; add a0,a2,a0; sw a0,0(a3);
     subw s5,s5,a1 *)
  Lemma lx_add :
    exists R', OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw lx_D) M OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
                  (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R' (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6BA.IbA_DistPre.dist_S) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes M (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 108)) (Z_to_le_bytes 4 (len + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateArms.BITSv hold e))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
      /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 25 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (hold / 2 ^ e) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (bits - e)
      /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [10; 12; 13; 21; 25]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R' q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q).
  Proof using All.
    pose proof (BITSv_bound hold e ltac:(lia)) as Bi.
    assert (P15 : 2 ^ e <= 2 ^ 15) by (apply Z.pow_le_mono_r; lia).
    assert (B92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold lx_D, dist_S. symex_pc_lit.
    symexF s6a_segs lxS_C 20%nat [false]
      [RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (11, EVar 33%nat); (25, EVar 34%nat); (21, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 16); (34%nat, 2^64); (35%nat, 64); (36%nat, 2^60); (37%nat, 2^60); (38%nat, 2^16)]
      NoRegions [FA; e; hold; bits; (S + 108) / 2 ^ 3 + 2147450880; S + 108; len] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrAU.f_inflateBack + 0x1d2c))) M s6a_rom) R' HR Hfr Hms.
    all: try idx.
    all: try sh_rd.
    all: try sh_sep.
    all: try sh_sep1.
    all: try side.
    all: try symexF_acc.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LXA" G end.
    exists R'. split; [symex_pc_lit; rewrite ?ls_idx0_probe, ?ls_idx0_probe' in Hms by lia;
                       rewrite ?Z.mod_small in Hms by lia; rewrite ?szwrap32_small in Hms by lia;
                       lazymatch type of Hms with ?T => first [exact Hms | idtac "HMS-LXA" T; fail] end|].
    split; [symex_reg HR (25%bv : reg) as Q; rewrite Q; f_equal; apply zalu_srl_small; lia|].
    split; [symex_reg HR (21%bv : reg) as Q; rewrite Q; f_equal; rewrite ?szwrap32_small by lia; lia | fr_done Hfr].
  Qed.
End Add.
End FXG.
