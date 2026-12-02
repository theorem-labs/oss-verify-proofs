(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require AddrAS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require DASImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A Require StackA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import Segs6a ShadowE1.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.J6BA Require Import IbCtx6a IbLib6a IbFp6a.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.A.Back.ZIBA Require Import IbEntA1.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Lemma iv_apart : forall a n b m, 0 < n -> 0 < m ->
  (forall x, a <= x < a + n -> ~ (b <= x < b + m)) -> a + n <= b \/ b + m <= a.
Proof.
  intros a n b m Hn Hm H.
  destruct (Z_lt_le_dec b a) as [L|L].
  - pose proof (H a ltac:(lia)). lia.
  - destruct (Z_lt_le_dec b (a + n)) as [L2|L2]; [|lia].
    exfalso. apply (H b); lia.
Qed.
Lemma sh_or : forall x N, N mod 32 = 0 -> (x < N \/ N + 64 <= x) ->
  x / 2 ^ 3 + 2147450881 <= N / 2 ^ 3 + 2147450880 \/ N / 2 ^ 3 + 2147450888 <= x / 2 ^ 3 + 2147450880.
Proof. intros x N HN Hx. Z.div_mod_to_equations. lia. Qed.
Lemma sh8_apart : forall N P n b c, amem_rng N 64 -> amem_rng P n -> P <= b -> c <= P + n -> b <= c ->
  c <= N / 2 ^ 3 + 2147450880 \/ N / 2 ^ 3 + 2147450888 <= b.
Proof.
  intros N P n b c HN HP H1 H2 H3. unfold amem_rng, SHB, HIGHMEM_LO in *.
  destruct HN as [HN|HN]; destruct HP as [HP|HP]; Z.div_mod_to_equations; lia.
Qed.
Lemma sh_lt64 : forall x, 0 <= x <= 2 ^ 47 -> x / 2 ^ 3 + 2147450881 <= 2 ^ 64.
Proof. intros x Hx. Z.div_mod_to_equations. lia. Qed.
Definition pcb_a1 : Z := (addr! (AddrAS.f_inflateBack + 0x114)).
Definition pcb_a2 : Z := (addr! (AddrAS.f_inflateBack + 0x1b8)).
Definition pcb_mid : Z := (addr! (AddrAS.f_inflateBack + 0x210)).
Definition nfsh (NF : Z) : Z := NF / 2 ^ 3 + 2147450880.
Ltac ent_side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Ltac ent_vq := first [ reflexivity | lia | (rewrite ?ShadowSym.shadow_of_div; unfold SHB; first [reflexivity | lia]) ].
Ltac ent_cthru :=
  lazymatch goal with
  | |- cell _ (wbytes _ (zw _) _) _ _ _ =>
      first [ apply cell_write_other; [ent_cthru | lia | lia | lia | rewrite ?length_Z_to_le_bytes; lia
                                      | rewrite ?length_Z_to_le_bytes; lia]
            | apply cell_ws; [lia | ent_vq | lia | lia] ]
  | |- cell _ _ _ _ _ => assumption
  end.
Ltac ent_agree :=
  intros x Hx; cbn [in_franges] in Hx; rewrite !wbytes_inside; rewrite ?length_Z_to_le_bytes; try lia; reflexivity.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.
Local Ltac symexF_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | zw ?z => z | Z_to_bv 64 ?z => z
               | _ => StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    let accs := eval vm_compute in (run_accs segs C fuel true dirs rds ss0) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hacc := fresh "Hacc" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | assert (Hacc : accs_ok RNG EE accs);
                [ idtac
                | let Haccs := fresh "Haccs" in
                  assert (Haccs : run_accs segs C fuel true dirs rds (entry_state pcz pins vbx (length pvals) sok)
                                  = accs) by (vm_compute; reflexivity);
                  destruct (symexF_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                            ss1 scs RNG
                            ltac:(vm_compute; reflexivity)
                            ltac:(reflexivity)
                            ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                            Hsc Hpins Hvb Hfb Hsok
                            ltac:(rewrite Haccs; exact Hacc))
                  as (R & HR & Hfr & Hinv & Hms);
                clear Hsc Hpins Hvb Hfb Hsok Hacc Haccs;
                let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
                change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
                cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
                symex_cbn_in Hms; symex_pc_lit_in Hms
              ] ] ] ] ] ]
    end
  end.
Local Ltac obF_sc :=
  unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac obF_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_vb :=
  cbn [vb_goals]; symex_cbn; repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac obF_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac obF_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac obF_acc :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
Local Ltac accq_clear := let X := fresh "accq" in pose proof I as X; clear - X.
Local Ltac accq_lia := first [ solve [ accq_clear; lia ] | lia ].
Local Ltac accq_dlia := first [ solve [ accq_clear; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ].
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        match goal with
        | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
            let b := lazymatch P with ?v + _ => v | ?v => v end in
            lazymatch X with context [b] => idtac end;
            eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n); [exact H | reflexivity | accq_lia | accq_dlia]
        end
    | _ =>
        match goal with
        | H : rng RNG ?lo ?len |- _ =>
            lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
            let b := lazymatch lo with ?v + _ => v | ?v => v end in
            lazymatch a with context [b] => idtac end;
            eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | accq_lia | accq_lia]
        end
    end
  end.
Definition ibA1_C : cfg := CFG [] [] [] [pcb_a1] [].
Definition ibA2_C : cfg := CFG [] [] [] [pcb_a2] [].
Definition ibA3_C : cfg := CFG [] [] [] [pcb_mid] [].
Lemma ib_ea1 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA NF : Z),
  getr R 9 = zw FA -> getr R 10 = zw NF -> getr R 25 = zw SHB ->
  AddrAS.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> AddrAS.img_hi <= NF -> NF + 64 <= 2 ^ 47 -> NF mod 32 = 0 ->
  (NF + 64 <= FA \/ FA + 472 <= NF) -> (nfsh NF + 8 <= FA \/ FA + 472 <= nfsh NF) ->
  (nfsh NF + 8 <= NF \/ NF + 64 <= nfsh NF) ->
  (forall x : word, FA + 464 <= bv_unsigned x < FA + 472 -> M x <> None) ->
  (forall x : word, NF <= bv_unsigned x < NF + 24 -> M x <> None) ->
  (forall x : word, nfsh NF <= bv_unsigned x < nfsh NF + 8 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG NF 64 -> rng RNG (NF / 2 ^ 3 + 2147450880) 8 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_ret0) M s6a_rom) (mkst R' (zw pcb_a1) M' s6a_rom)
    /\ getr R' 15 = zw NF /\ getr R' 14 = zw NF /\ getr R' 13 = zw (nfsh NF) /\ getr R' 19 = zw (-2)
    /\ (forall q, reg_in q [10; 11; 12; 13; 14; 15; 19]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (FA + 464) 8 NF /\ cell s6a_segs M' (nfsh NF + 4) 1 0
    /\ agree_out [(FA + 464, 8); (NF, 24); (nfsh NF, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA NF H9 H10 H24 HFA HFA2 HNF HNF2 HNF3 DfN DfS DNS WF WN WS Rf Rn Rns.
  assert (Ei : (addr! (AddrAS.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrAS.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrAS.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  unfold nfsh, SHB in *.
  assert (NS : 0 <= NF / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold pcb_ret0, pcb_a1. symex_pc_lit.
  symexF_open s6a_segs ibA1_C 40%nat [true] (@nil (option expr))
    [(9, EVar 32%nat); (10, EVar 33%nat); (25, ELit 2147450880)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47)]
    NoRegions [FA; NF] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x80))) M s6a_rom) R' HR Hfr Hms.
  6: obF_acc.
  5: obF_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try ent_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-A1" G end.
  exists R'. eexists. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-A1" T end; fail]|].
  do 4 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-A1" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split; [ent_cthru|]. split; [ent_cthru|].
  split; [ent_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
Lemma ib_ea2 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP S : Z),
  getr R 9 = zw FA -> getr R 22 = zw ZP -> getr R 25 = zw SHB ->
  AddrAS.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> 0 < ZP -> ZP + 112 <= 2 ^ 47 -> 0 < S -> S + 7176 <= 2 ^ 47 ->
  (ZP + 112 <= FA \/ FA + 472 <= ZP) -> (S + 7176 <= FA \/ FA + 472 <= S) -> (ZP + 112 <= S \/ S + 7176 <= ZP) ->
  amem_rng FA 472 -> amem_rng ZP 112 -> amem_rng S 7176 ->
  shz0 s6a_segs M ZP 112 -> shz0 s6a_segs M S 7176 -> cell s6a_segs M (ZP + 56) 8 S ->
  (forall x : word, FA <= bv_unsigned x < FA + 472 -> M x <> None) ->
  (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG ZP 112 -> rng RNG S 7176 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_a1) M s6a_rom) (mkst R' (zw pcb_a2) M' s6a_rom)
    /\ getr R' 17 = zw S /\ getr R' 16 = zw (ZP + 48)
    /\ (forall q, reg_in q [10; 11; 12; 17; 16]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (FA + 192) 8 (shadow_of (ZP + 48)) /\ cell s6a_segs M' (FA + 368) 8 (S + 8)
    /\ cell s6a_segs M' (FA + 360) 8 (shadow_of (S + 8)) /\ cell s6a_segs M' (FA + 216) 8 (S + 12)
    /\ cell s6a_segs M' (FA + 272) 8 BAD /\ cell s6a_segs M' (FA + 64) 8 TYPE
    /\ cell s6a_segs M' (FA + 208) 8 (shadow_of (S + 12))
    /\ cell s6a_segs M' (ZP + 48) 8 0 /\ cell s6a_segs M' (S + 8) 4 TYPE
    /\ agree_out [(FA + 192, 8); (ZP + 48, 8); (FA + 368, 8); (FA + 360, 8); (FA + 216, 8); (FA + 272, 8);
                  (FA + 64, 8); (S + 8, 4); (FA + 208, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA ZP S H9 H20 H24 HFA HFA2 HZ HZ2 HS HS2 DfZ DfS DZS AmF AmZ AmS Z0 S0 CS WF WZ WS Rf Rz Rs Rzs Rss.
  assert (Ei : (addr! (AddrAS.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrAS.img_hi) by (vm_compute; reflexivity).
  rewrite !ShadowSym.shadow_of_div. unfold SHB in *.
  unfold pcb_a1, pcb_a2. symex_pc_lit.
  symexF_open s6a_segs ibA2_C 60%nat [true; true; true; true; true; true]
    [RVal (ELit 0); RVal (EVar 34%nat); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)]
    [(9, EVar 32%nat); (22, EVar 33%nat); (25, ELit 2147450880)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47)]
    NoRegions [FA; ZP; S] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x114))) M s6a_rom) R' HR Hfr Hms.
  6: obF_acc.
  5: obF_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try sh_rd.
  all: try (apply (sh_apart_sub ZP 112 FA 472 _ _ _ AmZ AmF); lia).
  all: try (apply (sh_apart_sub S 7176 FA 472 _ _ _ AmS AmF); lia).
  all: try (apply (sh_apart_sub S 7176 ZP 112 _ _ _ AmS AmZ); lia).
  all: try (apply (sh_apart_sub S 7176 S 7176 _ _ _ AmS AmS); lia).
  all: try (apply (sh_apart_sub ZP 112 ZP 112 _ _ _ AmZ AmZ); lia).
  all: try (apply sh_lt64; lia).
  all: try ent_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-A2" G end.
  exists R'. eexists. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-A2" T end; fail]|].
  do 2 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-A2" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr Z0 S0 CS Rf Rz Rs Rzs Rss.
  do 9 (split; [first [ent_cthru | match goal with |- ?G => idtac "CELL-A2" G end; fail]|]).
  split; [ent_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
Lemma ib_ea3 : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA ZP S NF NIN : Z),
  getr R 9 = zw FA -> getr R 17 = zw S -> getr R 22 = zw ZP -> getr R 25 = zw SHB -> getr R 14 = zw NF ->
  getr R 15 = zw NF -> getr R 13 = zw (nfsh NF) ->
  AddrAS.img_hi <= FA -> FA + 472 <= 2 ^ 47 -> 0 < ZP -> ZP + 112 <= 2 ^ 47 -> 0 < S -> S + 7176 <= 2 ^ 47 ->
  AddrAS.img_hi <= NF -> NF + 64 <= 2 ^ 47 -> 0 <= NIN < 2 ^ 63 ->
  (ZP + 112 <= FA \/ FA + 472 <= ZP) -> (S + 7176 <= FA \/ FA + 472 <= S) -> (ZP + 112 <= S \/ S + 7176 <= ZP) ->
  (NF + 64 <= FA \/ FA + 472 <= NF) -> (ZP + 112 <= NF \/ NF + 64 <= ZP) -> (S + 7176 <= NF \/ NF + 64 <= S) ->
  amem_rng FA 472 -> amem_rng ZP 112 -> amem_rng S 7176 ->
  shz0 s6a_segs M ZP 112 -> shz0 s6a_segs M S 7176 -> cell s6a_segs M ZP 8 NIN ->
  (forall x : word, FA <= bv_unsigned x < FA + 472 -> M x <> None) ->
  (forall x : word, S + 12 <= bv_unsigned x < S + 16 -> M x <> None) ->
  (forall x : word, S + 76 <= bv_unsigned x < S + 80 -> M x <> None) ->
  (forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG ZP 112 -> rng RNG S 7176 -> rng RNG NF 64 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_a2) M s6a_rom) (mkst R' (zw pcb_mid) M' s6a_rom)
    /\ getr R' 5 = zw (S + 76) /\ getr R' 11 = zw NIN /\ getr R' 23 = zw (NF + 32) /\ getr R' 10 = zw (ZP + 8)
    /\ (forall q, reg_in q [5; 10; 11; 23]%bv = false -> getr R' q = getr R q)
    /\ cell s6a_segs M' (S + 12) 4 0 /\ cell s6a_segs M' (FA + 280) 8 (shadow_of (S + 76))
    /\ cell s6a_segs M' (S + 76) 4 0 /\ cell s6a_segs M' (FA + 248) 8 (shadow_of ZP)
    /\ cell s6a_segs M' (NF + 32) 8 NIN /\ cell s6a_segs M' (FA + 112) 8 NF
    /\ cell s6a_segs M' (FA + 104) 8 (shadow_of NF) /\ cell s6a_segs M' (FA + 96) 8 NF
    /\ agree_out [(S + 12, 4); (FA + 280, 8); (S + 76, 4); (FA + 248, 8); (NF + 32, 8); (FA + 112, 8); (FA + 104, 8);
                  (FA + 96, 8)] M M'
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R FA ZP S NF NIN H9 H17 H22 H24 H14 H15 H13 HFA HFA2 HZ HZ2 HS HS2 HNF HNF2 HNIN
    DfZ DfS DZS DfN DNZ DNS AmF AmZ AmS Z0 S0 CN WF WS1 WS2 WN Rf Rz Rs Rn Rzs Rss.
  assert (Ei : (addr! (AddrAS.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrAS.img_hi) by (vm_compute; reflexivity).
  rewrite !ShadowSym.shadow_of_div. unfold nfsh, SHB in *.
  assert (NS : 0 <= NF / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  unfold pcb_a2, pcb_mid. symex_pc_lit.
  symexF_open s6a_segs ibA3_C 40%nat [true; true]
    [RVal (ELit 0); RVal (ELit 0); RVal (EVar 37%nat)]
    [(9, EVar 32%nat); (17, EVar 33%nat); (22, EVar 34%nat); (25, ELit 2147450880); (14, EVar 35%nat);
     (15, EVar 35%nat); (13, EVar 36%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 47); (34%nat, 2 ^ 47); (35%nat, 2 ^ 47); (36%nat, 2 ^ 45); (37%nat, 2 ^ 63)]
    NoRegions [FA; S; ZP; NF; NF / 2 ^ 3 + 2147450880; NIN] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrAS.f_inflateBack + 0x1b8))) M s6a_rom) R' HR Hfr Hms.
  6: obF_acc.
  5: obF_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try sh_rd.
  all: try (apply (sh_apart_sub ZP 112 FA 472 _ _ _ AmZ AmF); lia).
  all: try (apply (sh_apart_sub S 7176 FA 472 _ _ _ AmS AmF); lia).
  all: try (apply (sh_apart_sub ZP 112 S 7176 _ _ _ AmZ AmS); lia).
  all: try (apply (sh_apart_sub S 7176 S 7176 _ _ _ AmS AmS); lia).
  all: try (apply sh_lt64; lia).
  all: try ent_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-A3" G end.
  exists R'. eexists. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-A3" T end; fail]|].
  do 4 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-A3" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr Z0 S0 CN Rf Rz Rs Rn Rzs Rss.
  do 8 (split; [first [ent_cthru | match goal with |- ?G => idtac "CELL-A3" G end; fail]|]).
  split; [ent_agree|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
