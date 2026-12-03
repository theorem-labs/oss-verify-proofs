(*                      (                     C5 DUA group A06, batch B7, written OK of the A06 planner          
         ,                  ):                               = the r2 ASan edition of         (     )                      
   (replay-free by grep -c), made by           's               (relabel log: -) +              ({'from': 11});
                   none. No statement or proof line changed. Users:          's B3 / B4 (the InflA_Call texts) and my
                  walks. The 11-15 header follows. *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Lv6a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): inf_leave's end (            ), to the return block +0x4f20:
   - after updatewindow (+0x4e94): a0 := frame 432, a3 := frame 424 (S + 8), t5 := s3 (left); a nonzero result:
     mode's shadow checked (s6), mode := frame 488 + 1 (MEM), s11 := Z_MEM_ERROR, to +0x4f20 (ia_lv6_fail); zero: on
     to +0x4eec (ia_lv6_ok);
   - from +0x4eec: s11 := Z_BUF_ERROR when ((in = have and out = left) or flush = Z_FINISH) and s11 = Z_OK (the
     sign-extended ret), to +0x4f20 (ia_lv6_buf / ia_lv6_keep). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_LenFast2a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a InflA_Lv5a.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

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

Definition lv6_E : Z := (addr! (AddrA.f_inflate + 0x4e88)).
Definition lv6E_C : cfg := CFG [] [] [] [lv6_E] [].
Definition lv6S_C : cfg := CFG [] [] [] [lv5_S] [].

Section Lv6u.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S FK left v : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H10 : getr R 10 = zw v.
  Hypothesis H19 : getr R 19 = zw left.
  (* zlib 1.4 (                 ): t5 is not read after updatewindow returns (the path reloads frame 448), so no t5 premise *)
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hfk : 0 <= FK < 2 ^ 63.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Hv : 0 <= v < 2 ^ 64.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C432 : cell s6a_segs M (FA + 416) 8 FK.
  Hypothesis C424 : cell s6a_segs M (FA + 408) 8 (S + 8).
  Hypothesis C488 : cell s6a_segs M (FA + 472) 8 BAD.
  (* zlib 1.4 (                 ): the return path reloads the mode's shadow address from frame 448 into a2 *)
  Hypothesis C456 : cell s6a_segs M (FA + 448) 8 ((S + 8) / 2 ^ 3 + 2147450880).
  Hypothesis WS : forall x : word, S <= bv_unsigned x < S + 7176 -> M x <> None.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Lemma ia_lv6_fail : v <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv5_RU) M s6a_rom)
                  (mkst R' (zw lv6_E) (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 (BAD + 1))) s6a_rom)
      /\ getr R' 23 = zw (-4) /\ getr R' 10 = zw FK
      /\ (forall q, reg_in q [10; 11; 12; 13; 23; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H10 H19 HFA HS Hfk Hl Hv DSF AmF AmS ZS C432 C424 C488 C456 WS Rf Rs Rsh.
    intros V0.
    pose proof (shz0_cell s6a_segs M S 7176 (S + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh8.
    pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. unfold SHB in R8, H25.
    pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8d. rewrite shadow_of_div in R8d. unfold SHB in R8d.
    let hide H := (let T := type of H in change (lhd T) in H) in hide DSF.
    unfold lv5_RU, lv6_E. symex_pc_lit.
    symexF s6a_segs lv6E_C 20%nat [false; false]
      [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (19, EVar 34%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^31); (35%nat, 2^60); (36%nat, 2^63); (37%nat, 2^48);
       (38%nat, 2^15)]
      NoRegions [FA; v; left; (S + 8) / 2 ^ 3 + 2147450880; FK; S + 8; BAD]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4df0))) M s6a_rom) R' HR Hfr Hms.
    all: try sh_rd.
    all: try side.
    all: try (unfold BAD; lia).
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV6F" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV6F" T end; fail]|].
    split; [symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.

  Lemma ia_lv6_ok : v = 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv5_RU) M s6a_rom) (mkst R' (zw lv5_S) M s6a_rom)
      /\ getr R' 10 = zw FK /\ getr R' 29 = zw left
      /\ (forall q, reg_in q [10; 11; 12; 13; 29]%bv = false -> getr R' q = getr R q).
  Proof using H9 H25 H10 H19 HFA HS Hfk Hl Hv DSF AmF AmS ZS C432 C424 C488 C456 WS Rf Rs Rsh.
    intros V0.
    pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8d. rewrite shadow_of_div in R8d. unfold SHB in R8d.
    unfold lv5_RU, lv5_S. symex_pc_lit.
    symexF s6a_segs lv6S_C 20%nat [true]
      [RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 35%nat)]
      [(9, EVar 32%nat); (10, EVar 33%nat); (19, EVar 34%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^31); (35%nat, 2^60); (36%nat, 2^63); (37%nat, 2^48)]
      NoRegions [FA; v; left; (S + 8) / 2 ^ 3 + 2147450880; FK; S + 8]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4df0))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV6O" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV6O" T end; fail]|].
    split; [symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (29%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.
End Lv6u.

(* the Z_BUF_ERROR selection as the code computes it (J6U/Infl6B's sel_* lemmas) *)
Lemma sel_flush4A : forall f, 0 <= f <= 6 -> ((f + -4) mod 2 ^ 64 <? 1) = (f =? 4).
Proof.
  intros f Hf. change (2 ^ 64) with 18446744073709551616.
  destruct (Z.eqb_spec f 4) as [->|NE]; [reflexivity|]. apply Z.ltb_ge. Z.to_euclidean_division_equations. lia.
Qed.
Lemma sel_inoutA : forall a b c d, 0 <= a -> 0 <= b -> 0 <= c -> 0 <= d ->
  (Z.lor (Z.lxor a b) (Z.lxor c d) <? 1) = ((a =? b) && (c =? d)).
Proof.
  intros a b c d Ha Hb Hc Hd.
  assert (X1 : 0 <= Z.lxor a b) by (apply Z.lxor_nonneg; lia).
  assert (X2 : 0 <= Z.lxor c d) by (apply Z.lxor_nonneg; lia).
  assert (X3 : 0 <= Z.lor (Z.lxor a b) (Z.lxor c d)) by (apply Z.lor_nonneg; lia).
  destruct (Z.eqb_spec a b) as [E1|E1]; destruct (Z.eqb_spec c d) as [E2|E2]; cbn [andb].
  - subst b d. rewrite !Z.lxor_nilpotent. reflexivity.
  - apply Z.ltb_ge. assert (Z.lxor c d <> 0) by (intros E; apply Z.lxor_eq in E; lia).
    assert (Z.lor (Z.lxor a b) (Z.lxor c d) <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia). lia.
  - apply Z.ltb_ge. assert (Z.lxor a b <> 0) by (intros E; apply Z.lxor_eq in E; lia).
    assert (Z.lor (Z.lxor a b) (Z.lxor c d) <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia). lia.
  - apply Z.ltb_ge. assert (Z.lxor a b <> 0) by (intros E; apply Z.lxor_eq in E; lia).
    assert (Z.lor (Z.lxor a b) (Z.lxor c d) <> 0) by (intros E; apply Z.lor_eq_0_iff in E; lia). lia.
Qed.
Lemma ret01A : forall x, 0 <= x -> (x <? 1) = (x =? 0).
Proof. intros x H. destruct (Z.eqb_spec x 0) as [->|NE]; [reflexivity | apply Z.ltb_ge; lia]. Qed.
Lemma sel01A : forall a b c : bool,
  (Z.land (Z.lor (if a then 1 else 0) (if b then 1 else 0)) (if c then 1 else 0) <> 0) <-> ((b || a) && c = true).
Proof. intros [|] [|] [|]; cbv; split; intros H; try reflexivity; try discriminate; exfalso; apply H; reflexivity. Qed.
Lemma sel01fA : forall a b c : bool,
  ((b || a) && c = false) -> Z.land (Z.lor (if a then 1 else 0) (if b then 1 else 0)) (if c then 1 else 0) = 0.
Proof. intros [|] [|] [|]; cbv; intros H; try reflexivity; discriminate. Qed.

Section Lv6r.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA inn have left out flush retu : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  (* zlib 1.4 (                 ): out is read from frame 432 (s4 holds out - left), the path starts at +0x4e50 *)
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis H24 : getr R 27 = zw have.
  Hypothesis H27 : getr R 23 = zw retu.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Ho : 0 <= out < 2 ^ 31.
  Hypothesis Hhv : 0 <= have < 2 ^ 31.
  Hypothesis Hin : 0 <= inn < 2 ^ 31.
  Hypothesis Hf : 0 <= flush <= 6.
  Hypothesis Hr : 0 <= retu < 2 ^ 64.
  Hypothesis C352 : cell s6a_segs M (FA + 336) 8 inn.
  Hypothesis C232 : cell s6a_segs M (FA + 232) 8 flush.
  Hypothesis C432 : cell s6a_segs M (FA + 432) 8 out.
  Hypothesis Rf : rng RNG FA 512.

  Definition bufc : bool := (((inn =? have) && (out =? left)) || (flush =? 4)) && (retu =? 0).

  Lemma ia_lv6_buf : bufc = true ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv5_S) M s6a_rom) (mkst R' (zw lv6_E) M s6a_rom)
      /\ getr R' 23 = zw (-5) /\ (forall q, reg_in q [11; 12; 13; 23]%bv = false -> getr R' q = getr R q).
  Proof using H9 H30 H24 H27 HFA Hl Ho Hhv Hin Hf Hr C352 C232 C432 Rf.
    intros B. unfold bufc in B. unfold lv5_S, lv6_E. symex_pc_lit.
    symexF s6a_segs lv6E_C 20%nat [false]
      [RVal (EVar 33%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (29, EVar 34%nat); (27, EVar 35%nat); (23, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 2^31);
       (38%nat, 2^31)]
      NoRegions [FA; out; left; have; retu; inn; flush]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4e50))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try (lazymatch goal with |- Z.land _ _ <> 0 =>
                rewrite sel_flush4A by lia; rewrite sel_inoutA by lia; rewrite ret01A by lia; apply sel01A; exact B
              end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LV6B" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV6B" T end; fail]|].
    split; [symex_reg HR (23%bv : reg) as A; rewrite A; reflexivity|].
    fr_done Hfr.
  Qed.

  Lemma ia_lv6_keep : bufc = false ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv5_S) M s6a_rom) (mkst R' (zw lv6_E) M s6a_rom)
      /\ (forall q, reg_in q [11; 12; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H30 H24 H27 HFA Hl Ho Hhv Hin Hf Hr C352 C232 C432 Rf.
    intros B. unfold bufc in B. unfold lv5_S, lv6_E. symex_pc_lit.
    symexF s6a_segs lv6E_C 20%nat [true]
      [RVal (EVar 33%nat); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      [(9, EVar 32%nat); (29, EVar 34%nat); (27, EVar 35%nat); (23, EVar 36%nat)]
      [(32%nat, 2^59); (33%nat, 2^31); (34%nat, 2^31); (35%nat, 2^31); (36%nat, 2^64); (37%nat, 2^31);
       (38%nat, 2^31)]
      NoRegions [FA; out; left; have; retu; inn; flush]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4e50))) M s6a_rom) R' HR Hfr Hms.
    all: try side.
    all: try (lazymatch goal with |- Z.land _ _ = 0 =>
                rewrite sel_flush4A by lia; rewrite sel_inoutA by lia; rewrite ret01A by lia; apply sel01fA; exact B
              end).
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LV6K" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV6K" T end; fail]|].
    fr_done Hfr.
  Qed.
End Lv6r.
End FXG.
