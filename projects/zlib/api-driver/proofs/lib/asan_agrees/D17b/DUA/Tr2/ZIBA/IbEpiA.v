(* reloc14 780a7a0b5929c9f29a4d88e556751a05 *)
(*            (ZIB_A, the epilogue,           ): inflateBack's ASan epilogue on the dsl ASan image (g-residue's
                   , +0x27ec .. +0x28a0), the fake path (a6 = NF <> 0): `next` out of scope (shadow byte 4 = f8), the
   frame's magic retired (NF + 0 = [a1115]), the frame's 8 shadow bytes f5, the frame's slot flag cleared through
   the flag pointer the frame keeps at NF + 56 (FrameA.fake_release_a's shape), a0 = ret, sp = s0, the 13 restores,
   ret.
   zlib 1.4 (unit-d           ,                      from + 0x27dc: F): the same pc and shape; NF and its shadow
   address come from frames 112 / 104 / 96 (1.3.1: 104 / 96 / 88), loaded in the order NF, shadow, NF. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.ZIBA Require Import IbEntA2.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*      step 3 (text-local; LiaFastL ed.4         ,     ): lia_fast's first branch is xlia without zify; the original lia
   is its fallback.           (helper under             ), for the save area's access goals of obF_acc *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

(*      (           's recipe, applied by           as helper under             ): TEXT-LOCAL symexF_open =
   E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins, Hvb, Hfb, Hsok, Hacc) are left OPEN; the
   main branch finishes in the same sentence. Goals after it: 1 sc, 2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal;
   closed LAST FIRST, one sentence each, with the branch tactics word for word. The engine is unchanged (    (1)). *)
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
(*      (           ): TEXT-LOCAL fast path for symexF's access goals, through E1/SymEx2F's documented hook
   symexF_acc_hook0 (redefined with ::=, #[local]: importers keep the engine's own fail). For an access at address a it
   tries only the rng facts whose base occurs in a and whose form (shadow or not) matches a's, and runs each arithmetic side
   goal first over an EMPTY context (the address terms are linear in the block base and constants), then over the whole
   context. When it fails, symexF_acc's own search runs as before, so every access the engine closed is still closed. *)
Local Ltac accq_clear := let X := fresh "accq" in pose proof I as X; clear - X.
Local Ltac accq_lia := first [ solve [ accq_clear; lia ] | lia ].
Local Ltac accq_dlia := first [ solve [ accq_clear; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ].
(*            's is_arithZ / keep_arith (                     ,     ): keep only the Z-arithmetic facts *)
Local Ltac is_arithZ T :=
  lazymatch T with
  | ?A /\ ?B => is_arithZ A; is_arithZ B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arith :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithZ T then fail else clear H
         end.
(*            the access goals need only the rng facts and Z arithmetic; clear the rest ONCE for goal 6 (Ltac profile pz1:
   per-attempt keep_arith was 70 percent of obF_acc, 130k is_arithZ calls), then the base-mismatch fallback is a plain lia *)
Local Ltac keep_arith_rng :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif (first [ is_arithZ T | lazymatch T with rng _ _ _ => idtac end ]) then fail else clear H
         end.
Local Ltac accq_klia := solve [ lia ].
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
        first [
        match goal with
        | H : rng RNG ?lo ?len |- _ =>
            lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
            let b := lazymatch lo with ?v + _ => v | ?v => v end in
            lazymatch a with context [b] => idtac end;
            eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | accq_lia | accq_lia]
        end
        (*           (helper,     ): the save area's accesses are at sp + k while their rng fact's base is fa_of sp, so the
           base test above misses them; try every non-shadow rng fact with the side goals over the Z-arithmetic facts only
           (keep_arith:            's, which keeps fa_of_bounds and the sp bounds and drops the cells) *)
      | match goal with
        | H : rng RNG ?lo ?len |- _ =>
            lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
            eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | accq_klia | accq_klia]
        end ]
    end
  end.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.

Lemma land_m2_evenA : forall x, x mod 2 = 0 -> Z.land x (-2) = x.
Proof.
  intros x Hx. change (-2) with (Z.lnot (Z.ones 1)). rewrite <- Z.ldiff_land, Z.ldiff_ones_r by lia.
  rewrite Z.shiftr_div_pow2, Z.shiftl_mul_pow2 by lia. change (2 ^ 1) with 2.
  pose proof (Z.div_mod x 2 ltac:(lia)). lia.
Qed.

Local Ltac tside :=
  first [ side
        | rewrite Z.pow_0_r, Z.mod_1_r; reflexivity
        | f_equal; apply land_m2_evenA; assumption ].

Definition pcb_epi0 : Z := (addr! (AddrA.f_inflateBack + 0x27dc)).
(* the return: to the saved ra (symex var 40) *)
Definition ibX_C : cfg := CFG [] [] [EVar 38%nat] [] [].

Lemma ib_epi : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (sp NF FL rc : Z)
                      (v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 : Z),
  getr R 9 = zw (fa_of sp) -> getr R 8 = zw sp -> getr R 19 = zw rc ->
  AddrA.img_hi + 1024 <= sp <= 2 ^ 47 -> sp mod 16 = 0 -> AddrA.img_hi <= NF -> NF + 64 <= 2 ^ 47 -> NF mod 32 = 0 ->
  0 < FL < 2 ^ 47 -> 0 <= rc < 2 ^ 64 ->
  0 <= v1 < 2 ^ 64 -> v1 mod 2 = 0 -> 0 <= v8 < 2 ^ 64 -> 0 <= v9 < 2 ^ 64 -> 0 <= v18 < 2 ^ 64 ->
  0 <= v19 < 2 ^ 64 -> 0 <= v20 < 2 ^ 64 -> 0 <= v21 < 2 ^ 64 -> 0 <= v22 < 2 ^ 64 -> 0 <= v23 < 2 ^ 64 ->
  0 <= v24 < 2 ^ 64 -> 0 <= v25 < 2 ^ 64 -> 0 <= v26 < 2 ^ 64 -> 0 <= v27 < 2 ^ 64 ->
  cell s6a_segs M (fa_of sp + 104) 8 (shadow_of NF) -> cell s6a_segs M (fa_of sp + 96) 8 NF ->
  cell s6a_segs M (fa_of sp + 112) 8 NF -> cell s6a_segs M (NF + 56) 8 FL ->
  cell s6a_segs M (sp - 8) 8 v1 -> cell s6a_segs M (sp - 16) 8 v8 -> cell s6a_segs M (sp - 24) 8 v9 ->
  cell s6a_segs M (sp - 32) 8 v18 -> cell s6a_segs M (sp - 40) 8 v19 -> cell s6a_segs M (sp - 48) 8 v20 ->
  cell s6a_segs M (sp - 56) 8 v21 -> cell s6a_segs M (sp - 64) 8 v22 -> cell s6a_segs M (sp - 72) 8 v23 ->
  cell s6a_segs M (sp - 80) 8 v24 -> cell s6a_segs M (sp - 88) 8 v25 -> cell s6a_segs M (sp - 96) 8 v26 ->
  cell s6a_segs M (sp - 104) 8 v27 ->
  (NF + 64 <= fa_of sp \/ sp <= NF) -> (FL + 1 <= fa_of sp \/ sp <= FL) -> (FL + 1 <= NF \/ NF + 64 <= FL) ->
  amem_rng (fa_of sp) (sp - fa_of sp) -> amem_rng NF 64 -> amem_rng FL 1 ->
  (forall x : word, NF <= bv_unsigned x < NF + 8 -> M x <> None) ->
  (forall x : word, shadow_of NF <= bv_unsigned x < shadow_of NF + 8 -> M x <> None) ->
  (forall x : word, bv_unsigned x = FL -> M x <> None) ->
  rng RNG (fa_of sp) (sp - fa_of sp) -> rng RNG NF 64 -> rng RNG (NF / 2 ^ 3 + 2147450880) 8 -> rng RNG FL 1 ->
  exists R' M', mstepsF s6a_segs RNG (mkst R (zw pcb_epi0) M s6a_rom) (mkst R' (zw v1) M' s6a_rom)
    /\ getr R' 10 = zw rc /\ getr R' 2 = zw sp
    /\ getr R' 1 = zw v1 /\ getr R' 8 = zw v8 /\ getr R' 9 = zw v9 /\ getr R' 18 = zw v18 /\ getr R' 19 = zw v19
    /\ getr R' 20 = zw v20 /\ getr R' 21 = zw v21 /\ getr R' 22 = zw v22 /\ getr R' 23 = zw v23 /\ getr R' 24 = zw v24
    /\ getr R' 25 = zw v25 /\ getr R' 26 = zw v26 /\ getr R' 27 = zw v27
    /\ (forall q, reg_in q [1; 2; 8; 9; 10; 11; 12; 14; 13; 15; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false ->
          getr R' q = getr R q)
    /\ (forall x : word, ~ (NF <= bv_unsigned x < NF + 8) -> ~ (shadow_of NF <= bv_unsigned x < shadow_of NF + 8) ->
          bv_unsigned x <> FL -> M' x = M x)
    /\ cell s6a_segs M' FL 1 0
    /\ (forall x : word, M x <> None -> M' x <> None).
Proof.
  intros RNG M R sp NF FL rc v1 v8 v9 v18 v19 v20 v21 v22 v23 v24 v25 v26 v27 H9 H8 H22
    Hsp Hsp16 HNF HNF2 HNF3 HFL Hrc Hv1 Hra2 B8 B9 B18 B19 B20 B21 B22 B23 B24 B25 B26 B27
    CSH C96 C112 C56 C1 C8 C9 C18 C19 C20 C21 C22 C23 C24 C25 C26 C27 DfN DfL DNL AmF AmN AmL WN WSN WFL
    Rf Rn Rns Rfl.
  pose proof (fa_of_bounds sp) as (Fa1 & Fa2). unfold IB_SAVE in *.
  assert (Ei : (addr! (AddrA.d__ZN6__asan18AsanMappingProfileE + 0x34)) < AddrA.img_hi) by (vm_compute; reflexivity).
  assert (Ei2 : AddrA.img_hi < 2 ^ 31) by (vm_compute; reflexivity).
  rewrite !ShadowSym.shadow_of_div. rewrite ShadowSym.shadow_of_div in CSH, WSN.
  assert (NS : 0 <= NF / 2 ^ 3 < 2 ^ 44) by (Z.div_mod_to_equations; lia).
  (* `next`'s 8 shadow bytes apart from the frame, the save area, the frame NF and the flag byte *)
  pose proof (sh8_apart NF (fa_of sp) (sp - fa_of sp) (fa_of sp) sp AmN AmF ltac:(lia) ltac:(lia) ltac:(lia)) as DSf.
  pose proof (sh8_apart NF NF 64 NF (NF + 64) AmN AmN ltac:(lia) ltac:(lia) ltac:(lia)) as DSN.
  pose proof (sh8_apart NF FL 1 FL (FL + 1) AmN AmL ltac:(lia) ltac:(lia) ltac:(lia)) as DSL.
  (* the save area's cells in the walk's address form *)
  replace (sp - 8) with (sp + -8) in C1 by lia. replace (sp - 16) with (sp + -16) in C8 by lia.
  replace (sp - 24) with (sp + -24) in C9 by lia. replace (sp - 32) with (sp + -32) in C18 by lia.
  replace (sp - 40) with (sp + -40) in C19 by lia. replace (sp - 48) with (sp + -48) in C20 by lia.
  replace (sp - 56) with (sp + -56) in C21 by lia. replace (sp - 64) with (sp + -64) in C22 by lia.
  replace (sp - 72) with (sp + -72) in C23 by lia. replace (sp - 80) with (sp + -80) in C24 by lia.
  replace (sp - 88) with (sp + -88) in C25 by lia. replace (sp - 96) with (sp + -96) in C26 by lia.
  replace (sp - 104) with (sp + -104) in C27 by lia.
  unfold pcb_epi0. symex_pc_lit.
  (*       the engine run in one sentence, its six obligations one sentence each, last first *)
  symexF_open s6a_segs ibX_C 80%nat [false]
    [RVal (EVar 36%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat);
     RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat);
     RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (EVar 46%nat); RVal (EVar 47%nat);
     RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat)]
    [(9, EVar 32%nat); (8, EVar 33%nat); (19, EVar 34%nat)]
    [(32%nat, 2 ^ 47); (33%nat, 2 ^ 48); (34%nat, 2 ^ 64); (35%nat, 2 ^ 47); (36%nat, 2 ^ 47); (37%nat, 2 ^ 47);
     (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64); (42%nat, 2 ^ 64); (43%nat, 2 ^ 64);
     (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64); (48%nat, 2 ^ 64); (49%nat, 2 ^ 64);
     (50%nat, 2 ^ 64)]
    NoRegions [fa_of sp; sp; rc; NF / 2 ^ 3 + 2147450880; NF; FL; v1; v8; v9; v18; v19; v20; v21; v22; v23; v24;
               v25; v26; v27] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x27dc))) M s6a_rom) R' HR Hfr Hms.
  6: first [ solve [ keep_arith_rng; obF_acc ] | obF_acc ].
  5: obF_sok.
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try tside.
  all: try ent_side.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-EPI" G end.
  exists R'. eexists. split; [first [exact Hms | match type of Hms with ?T => idtac "HMS-EPI" T end; fail]|].
  do 15 (split; [lazymatch goal with |- getr _ ?k = _ =>
                   symex_reg HR (k : reg) as A; rewrite A;
                   first [ reflexivity | f_equal; lia | match goal with |- ?G => idtac "REG-EPI" k G end; fail ]
                 end|]).
  split; [first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity]|].
  clear HR Hfr.
  split.
  { intros x X1 X2 X3. rewrite !wbytes_inside; [reflexivity | ..]; rewrite ?length_Z_to_le_bytes; try lia. }
  split; [ent_cthru|].
  intros x Hx. repeat apply wbytes_grows. exact Hx.
Qed.
End FXG.
