(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Lv2a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): inf_leave, the check's decision (+0x4d04 .. the call;             ),
   the twin of the end of           's lv_T1: wrap's shadow checked, then
   - ia_lv2_skipw: wrap & 4 = 0, to +0x4dbc;
   - ia_lv2_skipo: out = left, to +0x4dbc;
   - otherwise flags' and check's shadows checked, s10 := left, then the call UPDATE_CHECK(check, put - (out - left),
     out - left): ia_lv2_adler (flags = 0, adler32, return +0x4d78) and ia_lv2_crc (crc32, return +0x4d6c).
   flags is read with a sign-extending lw: fl32 is its low 32 bits. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbLib6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Lv1a.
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
Local Ltac szw := unfold szwrap; Z.to_euclidean_division_equations; lia.

(* the check's skip target, and the two calls' return points *)
(* zlib 1.4 (                 ): the check's skip target is +0x4d18 (the S4 offset port had +0x4d1c) *)
Definition lv2_K : Z := (addr! (AddrA.f_inflate + 0x4d18)).
Definition lv2_RA : Z := (addr! (AddrA.f_inflate + 0x4cd4)).
Definition lv2_RC : Z := (addr! (AddrA.f_inflate + 0x4cc8)).
Definition lv2K_C : cfg := CFG [] [] [] [lv2_K] [].
Definition lv2A_C : cfg := CFG [] [] [] [AddrA.f_adler32] [].
Definition lv2C_C : cfg := CFG [] [] [] [AddrA.f_crc32] [].

Section Lv2.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S PUT left out wrap fl32 check : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  (* zlib 1.4: a4 (x14) = &wrap, s4 (x20) = out - left (InflA_Lv1a.ia_lv1t), out read back from frame 432 *)
  Hypothesis H15 : getr R 14 = zw (S + 16).
  Hypothesis H29 : getr R 28 = zw (S + 28).
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H26 : getr R 20 = zw (out - left).
  Hypothesis H11 : getr R 11 = zw (out - left).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hp : out - left <= PUT < 2 ^ 63.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Ho : left <= out < 2 ^ 31.
  Hypothesis Hw : 0 <= wrap < 256.
  Hypothesis Hf : 0 <= fl32 < 2 ^ 32.
  Hypothesis Hc : 0 <= check < 2 ^ 64.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis CW : cell s6a_segs M (S + 16) 1 wrap.
  Hypothesis CF : cell s6a_segs M (S + 28) 4 fl32.
  Hypothesis CK : cell s6a_segs M (S + 40) 8 check.
  Hypothesis C416 : cell s6a_segs M (FA + 392) 8 (S + 40).
  Hypothesis C448 : cell s6a_segs M (FA + 424) 8 PUT.
  Hypothesis C432 : cell s6a_segs M (FA + 432) 8 out.
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    pose proof (shz0_cell s6a_segs M S 7176 (S + 16) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh16;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 28) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh24;
    pose proof (shz0_cell s6a_segs M S 7176 (S + 40) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh32;
    pose proof (shadow_of_range (S + 16) ltac:(lia)) as R16; pose proof (shadow_of_range (S + 28) ltac:(lia)) as R24;
    pose proof (shadow_of_range (S + 40) ltac:(lia)) as R32;
    unfold SHB in R16, R24, R32, H25;
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF;
    unfold lv2_K, lv2_RA, lv2_RC, lv1_A.

  Lemma ia_lv2_skipw : Z.land wrap 4 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv1_A) M s6a_rom) (mkst R' (zw lv2_K) M s6a_rom)
      /\ (forall q, reg_in q [12]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H15 HFA HS Hp Hl Ho Hw Hf Hc DSF AmF AmS ZS CW WS Rf Rs Rsh.
    intros W0. pre. symex_pc_lit.
    symF_open s6a_segs lv2K_C 10%nat [false; true]
      [RVal (ELit 0); RVal (EVar 34%nat)]
      [(9, EVar 32%nat); (14, EVar 33%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256)]
      NoRegions [FA; S + 16; wrap]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4c5c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LV2A-1" n.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LV2W" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV2W" T end; fail]|].
    fr_done Hfr.
  Qed.

  Lemma ia_lv2_skipo : Z.land wrap 4 <> 0 -> out = left ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv1_A) M s6a_rom) (mkst R' (zw lv2_K) M s6a_rom)
      /\ (forall q, reg_in q [12]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H15 H30 H26 HFA HS Hp Hl Ho Hw Hf Hc DSF AmF AmS ZS CW C432 WS Rf Rs Rsh.
    intros W4 OL. pre. symex_pc_lit.
    symF_open s6a_segs lv2K_C 10%nat [false; false; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 36%nat)]
      [(9, EVar 32%nat); (14, EVar 33%nat); (29, EVar 35%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^31); (36%nat, 2^31)]
      NoRegions [FA; S + 16; wrap; left; out]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4c5c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LV2A-2" n.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LV2O" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV2O" T end; fail]|].
    fr_done Hfr.
  Qed.

  Lemma ia_lv2_adler : Z.land wrap 4 <> 0 -> out <> left -> fl32 = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv1_A) M s6a_rom) (mkst R' (zw AddrA.f_adler32) M s6a_rom)
      /\ getr R' 1 = zw lv2_RA /\ getr R' 10 = zw check /\ getr R' 11 = zw (PUT - (out - left))
      /\ getr R' 12 = zw (out - left) /\ getr R' 22 = zw left /\ getr R' 19 = zw (shadow_of (S + 40))
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 19; 22]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H15 H29 H30 H26 H11 HFA HS Hp Hl Ho Hw Hf Hc DSF AmF AmS ZS CW CF CK C416 C448 C432 WS Rf Rs Rsh.
    intros W4 OL F0z. pre. symex_pc_lit.
    symF_open s6a_segs lv2A_C 30%nat [false; false; false; false; true; true]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0);
       RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (14, EVar 33%nat); (29, EVar 35%nat); (28, EVar 41%nat);
       (20, EVar 42%nat); (11, EVar 42%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^48);
       (38%nat, 2^32); (39%nat, 2^64); (40%nat, 2^63); (41%nat, 2^48); (42%nat, 2^31)]
      NoRegions [FA; S + 16; wrap; left; out; S + 40; fl32; check; PUT; S + 28; out - left]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4c5c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LV2A-3" n.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: try szw.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LV2A" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV2A" T end; fail]|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia | f_equal; szw]|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia | f_equal; szw]|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A, shadow_of_div; reflexivity|].
    fr_done Hfr.
  Qed.

  Lemma ia_lv2_crc : Z.land wrap 4 <> 0 -> out <> left -> fl32 <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv1_A) M s6a_rom) (mkst R' (zw AddrA.f_crc32) M s6a_rom)
      /\ getr R' 1 = zw lv2_RC /\ getr R' 10 = zw check /\ getr R' 11 = zw (PUT - (out - left))
      /\ getr R' 12 = zw (out - left) /\ getr R' 22 = zw left /\ getr R' 19 = zw (shadow_of (S + 40))
      /\ (forall q, reg_in q [1; 10; 11; 12; 13; 19; 22]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H15 H29 H30 H26 H11 HFA HS Hp Hl Ho Hw Hf Hc DSF AmF AmS ZS CW CF CK C416 C448 C432 WS Rf Rs Rsh.
    intros W4 OL F0z. pre. symex_pc_lit.
    symF_open s6a_segs lv2C_C 30%nat [false; false; false; false; true; false]
      [RVal (ELit 0); RVal (EVar 34%nat); RVal (EVar 36%nat); RVal (ELit 0); RVal (EVar 37%nat); RVal (ELit 0);
       RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)]
      [(9, EVar 32%nat); (14, EVar 33%nat); (29, EVar 35%nat); (28, EVar 41%nat);
       (20, EVar 42%nat); (11, EVar 42%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 256); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^48);
       (38%nat, 2^32); (39%nat, 2^64); (40%nat, 2^63); (41%nat, 2^48); (42%nat, 2^31)]
      NoRegions [FA; S + 16; wrap; left; out; S + 40; fl32; check; PUT; S + 28; out - left]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4c5c))) M s6a_rom) R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LV2A-4" n.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: try szw.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LV2C" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV2C" T end; fail]|].
    split; [symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (11%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia | f_equal; szw]|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; first [reflexivity | f_equal; lia | f_equal; szw]|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A, shadow_of_div; reflexivity|].
    fr_done Hfr.
  Qed.
End Lv2.
End FXG.
