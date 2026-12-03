(*            (shared C5               , rules               ):                              ,                 11-15 text                       (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                    driver-world (dsl-ASan,                   tree) edition of my        InflA_Lv5a.v (md5                                 ): LN. paths to the top level, AddrA values by name *)
(* inflate() on ASan, G0 (g-residue,           ): inf_leave, the updatewindow decision (+0x4e68 .. the call or +0x4eec;
               ): wsize (S + 60) <> 0, or out <> left and mode < BAD and (flush <> Z_FINISH or mode < CHECK), calls
   updatewindow(strm, strm->next_out, out - left) (return +0x4e94; next_out's shadow checked, s3 := left); otherwise on
   to +0x4eec. Six lemmas, one per path. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflCtx6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6A Require Import InflA_Lv4a.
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

(* updatewindow's return, and the path past the call.
   zlib 1.4 (                 ), read from the 1.4 image: the decision at +0x4dc4 reads wsize (a6 = &wsize), then for
   wsize = 0 `out` from frame 432 (beq out, t4), mode in a2 (          ), flush from frame 232 (bne 4), mode again
   (          ); the call path +0x4dcc checks next_out's shadow, s3 := left, a2 := s4 (= out - left), `jal`
   updatewindow (ra = +0x4df0). The skip target is +0x4e50 (the S4 offset port had +0x4e54). *)
Definition lv5_RU : Z := (addr! (AddrA.f_inflate + 0x4df0)).
Definition lv5_S : Z := (addr! (AddrA.f_inflate + 0x4e50)).
Definition lv5U_C : cfg := CFG [] [] [] [AddrA.f_updatewindow] [].
Definition lv5S_C : cfg := CFG [] [] [] [lv5_S] [].

Section Lv5.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA ZP S PUT left out ws mode flush : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H18 : getr R 18 = zw ZP.
  Hypothesis H25 : getr R 21 = zw SHB.
  Hypothesis H16 : getr R 16 = zw (S + 72).
  Hypothesis H12 : getr R 12 = zw mode.
  (* 1.4: s4 (x20) = out - left from the totals (InflA_Lv1a.ia_lv1t); out itself is read from frame 432 *)
  Hypothesis H26 : getr R 20 = zw (out - left).
  Hypothesis H30 : getr R 29 = zw left.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HZP : 0 < ZP < 2 ^ 47.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis Hp : 0 <= PUT < 2 ^ 63.
  Hypothesis Hl : 0 <= left < 2 ^ 31.
  Hypothesis Ho : left <= out < 2 ^ 31.
  Hypothesis Hws : 0 <= ws < 2 ^ 31.
  Hypothesis Hm : 0 <= mode < 2 ^ 31.
  Hypothesis Hf : 0 <= flush < 2 ^ 31.
  Hypothesis DZF : ZP + 112 <= FA \/ FA + 512 <= ZP.
  Hypothesis DSF : S + 7176 <= FA \/ FA + 512 <= S.
  Hypothesis DZS : ZP + 112 <= S \/ S + 7176 <= ZP.
  Hypothesis AmF : LayoutA.amem_rng FA 512.
  Hypothesis AmZ : LayoutA.amem_rng ZP 112.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZZ : shz0 s6a_segs M ZP 112.
  Hypothesis CWS : cell s6a_segs M (S + 72) 4 ws.
  Hypothesis C368 : cell s6a_segs M (FA + 360) 8 (shadow_of (ZP + 24)).
  Hypothesis C232 : cell s6a_segs M (FA + 232) 8 flush.
  Hypothesis C432 : cell s6a_segs M (FA + 432) 8 out.
  Hypothesis CZ24 : cell s6a_segs M (ZP + 24) 8 PUT.
  Hypothesis Rf : rng RNG FA 512.
  Hypothesis Rz : rng RNG ZP 112.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rzsh : rng RNG (ZP / 2 ^ 3 + 2147450880) 14.

  Local Ltac pre :=
    pose proof (shz0_cell s6a_segs M ZP 112 (ZP + 24) ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as Sh24;
    pose proof (shadow_of_range (ZP + 24) ltac:(lia)) as R24; unfold SHB in R24, H25;
    let hide H := (let T := type of H in change (lhd T) in H) in hide DZF; hide DSF; hide DZS;
    unfold lv4_D, lv5_RU, lv5_S.

  (* the call's post (1.4: ra = x1) *)
  Definition lv5_call_post (R' : bvmap 5 word) : Prop :=
    getr R' 1 = zw lv5_RU /\ getr R' 10 = zw ZP /\ getr R' 11 = zw PUT /\ getr R' 12 = zw (out - left)
    /\ getr R' 19 = zw left /\ (forall q, reg_in q [1; 10; 11; 12; 13; 19]%bv = false -> getr R' q = getr R q).

  (*     (         ): the call run cut into sentences (was one call_run sentence, 2.8 s): call_open = symexF as
     SymSplitF6a's symF_open (same arguments), then in the lemma the six assertions one sentence each, the side sweeps
     (try sh_rd / try side / the division closer, as call_run ran them on every goal), then call_tail on the walk goal *)
  Local Ltac call_open brs rds R' HR Hfr Hms :=
    symF_open s6a_segs lv5U_C 40%nat brs rds
      [(9, EVar 32%nat); (18, EVar 33%nat); (16, EVar 34%nat); (29, EVar 36%nat); (20, EVar 37%nat);
       (12, EVar 42%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31);
       (38%nat, 2^31); (39%nat, 2^60); (40%nat, 2^63); (41%nat, 2^31); (42%nat, 2^31)]
      NoRegions [FA; ZP; S + 72; out; left; out - left; ws; shadow_of (ZP + 24); PUT; flush; mode]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4dc4))) M s6a_rom) R' HR Hfr Hms.
  Local Ltac call_tail R' HR Hfr Hms :=
    lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV5CALL" G end;
    exists R'; split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV5CALL" T end; fail]|];
    split; [let A := fresh "A" in symex_reg HR (1%bv : reg) as A; rewrite A; reflexivity|];
    split; [let A := fresh "A" in symex_reg HR (10%bv : reg) as A; rewrite A; reflexivity|];
    split; [let A := fresh "A" in symex_reg HR (11%bv : reg) as A; rewrite A; reflexivity|];
    split; [let A := fresh "A" in symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|];
    split; [let A := fresh "A" in symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|];
    fr_done Hfr.

  Local Ltac skip_run brs rds :=
    let R' := fresh "R'" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
    symexF s6a_segs lv5S_C 40%nat brs rds
      [(9, EVar 32%nat); (18, EVar 33%nat); (16, EVar 34%nat); (29, EVar 36%nat); (20, EVar 37%nat);
       (12, EVar 42%nat); (21, ELit 2147450880)]
      [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^48); (35%nat, 2^31); (36%nat, 2^31); (37%nat, 2^31);
       (38%nat, 2^31); (39%nat, 2^60); (40%nat, 2^63); (41%nat, 2^31); (42%nat, 2^31)]
      NoRegions [FA; ZP; S + 72; out; left; out - left; ws; shadow_of (ZP + 24); PUT; flush; mode]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflate + 0x4dc4))) M s6a_rom) R' HR Hfr Hms;
    try side;
    lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LV5SKIP" G end;
    exists R'; split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-LV5SKIP" T end; fail]|];
    fr_done Hfr.

  Lemma ia_lv5_callw : ws <> 0 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv4_D) M s6a_rom) (mkst R' (zw AddrA.f_updatewindow) M s6a_rom)
      /\ lv5_call_post R'.
  Proof using H9 H18 H25 H16 H12 H26 H30 HFA HZP HS Hp Hl Ho Hws Hm Hf DZF DSF DZS AmF AmZ AmS ZZ CWS C368 C232
              C432 CZ24 Rf Rz Rs Rzsh.
    intros W0. pre. unfold lv5_call_post. symex_pc_lit.
    call_open [false; true] [RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 40%nat)] R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LV5A-1" n.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    call_tail R' HR Hfr Hms.
  Qed.

  Lemma ia_lv5_skipo : ws = 0 -> out = left ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv4_D) M s6a_rom) (mkst R' (zw lv5_S) M s6a_rom)
      /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H18 H25 H16 H12 H26 H30 HFA HZP HS Hp Hl Ho Hws Hm Hf DZF DSF DZS AmF AmZ AmS ZZ CWS C368 C232
              C432 CZ24 Rf Rz Rs Rzsh.
    intros W0 OL. pre. symex_pc_lit.
    skip_run [true; true] [RVal (EVar 38%nat); RVal (EVar 35%nat)].
  Qed.

  Lemma ia_lv5_skipm : ws = 0 -> out <> left -> 16208 < mode ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv4_D) M s6a_rom) (mkst R' (zw lv5_S) M s6a_rom)
      /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H18 H25 H16 H12 H26 H30 HFA HZP HS Hp Hl Ho Hws Hm Hf DZF DSF DZS AmF AmZ AmS ZZ CWS C368 C232
              C432 CZ24 Rf Rz Rs Rzsh.
    intros W0 OL HB. pre. symex_pc_lit.
    skip_run [true; false; true] [RVal (EVar 38%nat); RVal (EVar 35%nat)].
  Qed.

  Lemma ia_lv5_callf : ws = 0 -> out <> left -> mode <= 16208 -> flush <> 4 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv4_D) M s6a_rom) (mkst R' (zw AddrA.f_updatewindow) M s6a_rom)
      /\ lv5_call_post R'.
  Proof using H9 H18 H25 H16 H12 H26 H30 HFA HZP HS Hp Hl Ho Hws Hm Hf DZF DSF DZS AmF AmZ AmS ZZ CWS C368 C232
              C432 CZ24 Rf Rz Rs Rzsh.
    intros W0 OL HB F4. pre. unfold lv5_call_post. symex_pc_lit.
    call_open [true; false; false; true; true]
      [RVal (EVar 38%nat); RVal (EVar 35%nat); RVal (EVar 41%nat); RVal (EVar 39%nat); RVal (ELit 0);
       RVal (EVar 40%nat)] R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LV5A-2" n.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    call_tail R' HR Hfr Hms.
  Qed.

  Lemma ia_lv5_callm : ws = 0 -> out <> left -> mode <= 16205 -> flush = 4 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv4_D) M s6a_rom) (mkst R' (zw AddrA.f_updatewindow) M s6a_rom)
      /\ lv5_call_post R'.
  Proof using H9 H18 H25 H16 H12 H26 H30 HFA HZP HS Hp Hl Ho Hws Hm Hf DZF DSF DZS AmF AmZ AmS ZZ CWS C368 C232
              C432 CZ24 Rf Rz Rs Rzsh.
    intros W0 OL HB F4. pre. unfold lv5_call_post. symex_pc_lit.
    call_open [true; false; false; false; true; true]
      [RVal (EVar 38%nat); RVal (EVar 35%nat); RVal (EVar 41%nat); RVal (EVar 39%nat); RVal (ELit 0);
       RVal (EVar 40%nat)] R' HR Hfr Hms.
    6: symF_ob_acc.
    5: symF_ob_sok.
    4: symF_ob_fb.
    3: symF_ob_vb.
    2: symF_ob_pins.
    1: symF_ob_sc.
    all: let n := numgoals in idtac "NG-LV5A-3" n.
    all: try sh_rd.
    all: try side.
    all: try (lazymatch goal with |- context [_ / 2 ^ 3] => Z.div_mod_to_equations; lia end).
    call_tail R' HR Hfr Hms.
  Qed.

  Lemma ia_lv5_skipc : ws = 0 -> out <> left -> 16205 < mode <= 16208 -> flush = 4 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw lv4_D) M s6a_rom) (mkst R' (zw lv5_S) M s6a_rom)
      /\ (forall q, reg_in q [11; 13]%bv = false -> getr R' q = getr R q).
  Proof using H9 H18 H25 H16 H12 H26 H30 HFA HZP HS Hp Hl Ho Hws Hm Hf DZF DSF DZS AmF AmZ AmS ZZ CWS C368 C232
              C432 CZ24 Rf Rz Rs Rzsh.
    intros W0 OL HB F4. pre. symex_pc_lit.
    skip_run [true; false; false; false; false] [RVal (EVar 38%nat); RVal (EVar 35%nat); RVal (EVar 41%nat)].
  Qed.
End Lv5.
End FXG.
