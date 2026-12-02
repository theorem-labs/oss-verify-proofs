(* ZIB_A, arm group TABLE (       ,           ): the ASan twin of                CODELENS after the decode on the dsl ASan
   image. Decoded (+0xeb0, a1 = the entry's address, s3 = here.bits): here.val's shadow byte, here.val; below 16 the
   literal (+0xed0): have from S + 156 (shadow byte through s6), have + 1 stored, lens[have]'s shadow byte, DROPBITS
   (s3), lens[have] = val, s3 = S + 148 from frame 232, and the loop's check (+0x11c4): the shadow bytes of have / nlen /
   ndist (s6, the arm temps FA + 384 / 72), have, nlen (s3), ndist (frame 216); have < nlen + ndist back to the body
   +0xd64, else the loop's end +0xc60. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack InflateGarbBase.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.DslSpec Require ZArmsGen.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_Tab6a IbA_Cl1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit v1 (            , shared with         ): TEXT-LOCAL symexF access-goal fast path, word for word the
   replay-free         IbA_Cl1a.v hooks (its l.41-83). Profile of IbA_DistSym2a.ds_link (round p6): symexF_acc 60% of the
   sentence (250 calls, every rng fact tried with lia). The hooks try only the rng fact whose base occurs in the address. *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (shadow_of _), _) => rewrite ShadowSym.shadow_of_div; symexF_acc_div
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [zaluw] => idtac
      | ?X / 2 ^ 3 + ?c =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                  lazymatch X with context [P] => idtac end;
                  apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len E n (Z.of_nat n));
                    [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
              end
          end
      | _ =>
          lazymatch goal with
          | |- acc_in ?RNG (_, ?n) =>
              match goal with
              | H : rng RNG ?lo ?len |- _ =>
                  lazymatch E with context [lo] => idtac end;
                  apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
              end
          end
      end
  end.
Local Ltac symexF_acc_hook ::=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + ?c), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
          apply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len (X / 2 ^ 3 + c) n (Z.of_nat n));
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  | |- acc_in ?RNG (zw ?E, ?n) =>
      match goal with
      | H : rng RNG ?lo ?len |- _ => apply (rng_acc_litZ RNG lo len E n (Z.of_nat n)); [exact H | reflexivity | lia | lia]
      end
  end.
(*      (           's              block, copied word for word by             's A08 kit): text-local OPEN form of E1/SymEx2F.symexF, word for word except that its six side assertions are
   left open (first branch idtac) and closed by their own sentences `6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb.
   2: sfo_pins. 1: sfo_sc.` (the branch tactics word for word), so no ENGINE sentence is over the      gate. *)
Local Ltac sfo_sc := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ]; symex_cbn; symex_auto.
Local Ltac sfo_pins := cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_vb := cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac sfo_fb := cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac sfo_sok := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn; try symexF_acc.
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

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac refold :=
  try (match goal with |- context [?x mod 2 ^ 64 / 2 ^ 3] => rewrite (Z.mod_small x (2 ^ 64)) by lia end);
  try (match goal with |- context [?x / 2 ^ 3 + 2147450880 + 1] =>
         replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia end).

(* the loop's check, its end, and the repeat codes' dispatch *)
Definition cl_J : Z := (addr! (AddrA.f_inflateBack + 0x11dc)).
Definition cl_E : Z := (addr! (AddrA.f_inflateBack + 0xc10)).
Definition clJ_C : cfg := CFG [] [] [] [cl_J] [].
Definition clLE_C : cfg := CFG [] [] [] [tab_L; cl_E] [].

(** here.val < 16 (zlib 1.4,                          from +0xeb8): here.val's shadow byte, have's shadow byte through
    s3, have's cell through frame 384, have + 1 stored, lens[have]'s shadow byte (lens from frame 440), DROPBITS(here.bits),
    lens[have] = val, s8 = &codes again from frame 80, to the check +0x11dc *)
Lemma cl_lit : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S FN hold bits hb hv i : Z) (codes : Z -> Z),
  getr R 9 = zw FA -> getr R 25 = zw SHB -> getr R 11 = zw (S + 1384 + 4 * i) -> getr R 24 = zw hb ->
  getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880) ->
  getr R 27 = zw hold -> getr R 18 = zw bits ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 47 -> S mod 16 = 0 -> 0 <= i < 1444 -> 0 <= hold < 2 ^ 64 -> 0 <= hb <= bits -> bits < 64 ->
  0 <= hv < 316 -> code_val (codes i) < 16 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA FN -> 472 <= FN ->
  shz0 s6a_segs M S 7176 -> cells s6a_segs M (S + 1384) 4 4 1444 codes ->
  cell s6a_segs M (S + 156) 4 hv -> cell s6a_segs M (FA + 384) 8 (S + 156) -> cell s6a_segs M (FA + 440) 8 (S + 168) ->
  cell s6a_segs M (FA + 80) 8 (S + 1384) ->
  (forall x : word, S + 156 <= bv_unsigned x < S + 160 -> M x <> None) ->
  (forall x : word, S + 168 <= bv_unsigned x < S + 808 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw cl_C) M s6a_rom)
                (mkst R' (zw cl_J) (wbytes (wbytes M (zw (S + 156)) (Z_to_le_bytes 4 (hv + 1)))
                                           (zw (S + 168 + hv * 2 ^ 1)) (Z_to_le_bytes 2 (code_val (codes i)))) s6a_rom)
    /\ getr R' 27 = zw (hold / 2 ^ hb) /\ getr R' 18 = zw (bits - hb) /\ getr R' 24 = zw (S + 1384)
    /\ (forall q, reg_in q [10; 11; 12; 13; 18; 24; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S FN hold bits hb hv i codes H9 H24 H11 H19 H22 H26 H18 HFA HS HSa Hi Hh Hb Hb64 Hhv Hv DS AmS AmF HFN Zs
         TAB Chv C384 C440 C80 WS WL FpF FpS FpSs.
  unfold cl_C, cl_J. unfold SHB in H24.
  pose proof (shadow_of_range (S + 156) ltac:(lia)) as R140. pose proof (shadow_of_range (S + 1384 + 4 * i + 2) ltac:(lia)) as RV.
  pose proof (shadow_of_range (S + 168 + hv * 2 ^ 1) ltac:(lia)) as RL.
  rewrite shadow_of_div in R140, RV, RL. unfold SHB in R140, RV, RL.
  pose proof (code_val_range (codes i)) as Rv.
  symexF_open s6a_segs clJ_C 40%nat [false; false; false; false]
    [RVal (ELit 0); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat);
     RVal (ELit 0); RVal (EVar 42%nat)]
    [(9, EVar 32%nat); (25, ELit 2147450880); (11, EVar 33%nat); (24, EVar 34%nat); (19, EVar 35%nat);
     (27, EVar 36%nat); (18, EVar 37%nat)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 64); (35%nat, 2^60); (36%nat, 2^64); (37%nat, 64);
     (38%nat, 16); (39%nat, 2^48); (40%nat, 316); (41%nat, 2^48); (42%nat, 2^48)]
    NoRegions [FA; S + 1384 + 4 * i; hb; (S + 156) / 2 ^ 3 + 2147450880; hold; bits; code_val (codes i); S + 156; hv;
               S + 168; S + 1384] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0xeb8))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: refold.
  all: try (apply (ctab_read_val s6a_segs _ _ _ _ _ _ TAB); [lia | lia]).
  all: try sh_rd.
  all: try sh_sep.
  all: try side.
  all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-LIT" G end.
  exists R'. split; [symex_pc_lit; first [(exact Hms) | match type of Hms with ?T => idtac "HMS-LIT" T end; fail]|].
  split; [symex_reg HR (27%bv : reg) as A; rewrite A; first [rewrite zalu_srl_small by lia; reflexivity
                                                           | match goal with |- ?G => idtac "G26-LIT" G end; fail]|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|].
  split; [symex_reg HR (24%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.

(** the loop's check: have < nlen + ndist back to the body, else the end *)
Section Chk.
  (* zlib 1.4 (                       ): s3 = have's shadow address, s4 = nlen's; have / nlen / ndist through frames
     384 / 232 / 224, ndist's shadow address from frame 88; the end runs on through mode's shadow byte (+0xc00) *)
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S FN hv nlen ndist : Z).
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H22 : getr R 19 = zw ((S + 156) / 2 ^ 3 + 2147450880).
  Hypothesis H20 : getr R 20 = zw ((S + 148) / 2 ^ 3 + 2147450880).
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 47.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hhv : 0 <= hv <= 316.
  Hypothesis Hn : 257 <= nlen <= 286.
  Hypothesis Hd : 1 <= ndist <= 30.
  Hypothesis DS : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis AmF : LayoutA.amem_rng FA FN.
  Hypothesis HFN : 472 <= FN.
  Hypothesis Zs : shz0 s6a_segs M S 7176.
  Hypothesis C384 : cell s6a_segs M (FA + 384) 8 (S + 156).
  Hypothesis C88 : cell s6a_segs M (FA + 88) 8 ((S + 152) / 2 ^ 3 + 2147450880).
  Hypothesis C232 : cell s6a_segs M (FA + 232) 8 (S + 148).
  Hypothesis C216 : cell s6a_segs M (FA + 224) 8 (S + 152).
  Hypothesis C360 : cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)).
  Hypothesis Chv : cell s6a_segs M (S + 156) 4 hv.
  Hypothesis Cn : cell s6a_segs M (S + 148) 4 nlen.
  Hypothesis Cd : cell s6a_segs M (S + 152) 4 ndist.
  Variable RNG : footprint.
  Hypothesis FpF : rng RNG FA 472.
  Hypothesis FpS : rng RNG S 7176.
  Hypothesis FpSs : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    pose proof (shadow_of_range (S + 148) ltac:(lia)) as R132; pose proof (shadow_of_range (S + 152) ltac:(lia)) as R136;
    pose proof (shadow_of_range (S + 156) ltac:(lia)) as R140;
    rewrite shadow_of_div in R132, R136, R140; unfold SHB in R132, R136, R140.

  Lemma cl_jloop : hv < nlen + ndist ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw cl_J) M s6a_rom) (mkst R' (zw tab_L) M s6a_rom)
      /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hlt. pre. unfold cl_J, tab_L.
    symexF_open s6a_segs clLE_C 30%nat [false; false; false; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0);
       RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat)]
      [(9, EVar 32%nat); (19, EVar 33%nat); (20, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 317); (37%nat, 2^60); (38%nat, 2^48);
       (39%nat, 287); (40%nat, 2^48); (41%nat, 31)]
      NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; (S + 148) / 2 ^ 3 + 2147450880; S + 156; hv;
                 (S + 152) / 2 ^ 3 + 2147450880; S + 148; nlen; S + 152; ndist] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x11dc))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-JL" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-JL" T end; fail]| fr_done Hfr].
  Qed.

  Lemma cl_jend : nlen + ndist <= hv ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw cl_J) M s6a_rom) (mkst R' (zw cl_E) M s6a_rom)
      /\ (forall q, reg_in q [10; 11; 12]%bv = false -> getr R' q = getr R q).
  Proof.
    intros Hge. pre. unfold cl_J, cl_E.
    pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. rewrite shadow_of_div in R8, C360. unfold SHB in R8.
    symexF_open s6a_segs clLE_C 30%nat [false; false; false; false; true]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (ELit 0);
       RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (ELit 0)]
      [(9, EVar 32%nat); (19, EVar 33%nat); (20, EVar 34%nat)]
      [(32%nat, 2^59); (33%nat, 2^60); (34%nat, 2^60); (35%nat, 2^48); (36%nat, 317); (37%nat, 2^60); (38%nat, 2^48);
       (39%nat, 287); (40%nat, 2^48); (41%nat, 31); (42%nat, 2^60)]
      NoRegions [FA; (S + 156) / 2 ^ 3 + 2147450880; (S + 148) / 2 ^ 3 + 2147450880; S + 156; hv;
                 (S + 152) / 2 ^ 3 + 2147450880; S + 148; nlen; S + 152; ndist; (S + 8) / 2 ^ 3 + 2147450880]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x11dc))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try side.
    all: lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "LEFT-JE" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-JE" T end; fail]| fr_done Hfr].
  Qed.
End Chk.
End FXG.
