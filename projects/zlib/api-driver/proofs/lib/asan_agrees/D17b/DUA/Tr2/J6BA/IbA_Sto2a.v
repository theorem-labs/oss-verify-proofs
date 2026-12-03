(* ZIB_A, arm group Stored (g-residue,           ): the STORED arm's check and length store on the dsl ASan image, and
   its end (            the check +0x738 ((hold & 0xffff) ^ (hold >> 16) = 0xffff); passed: the shadow of state+92
   checked through s9 = (S + 108) >> 3, length = hold & 0xffff stored, s2 = put, s11 = S + 156, s10 = in_desc, on to the
   copy loop +0x77c, or to the end +0xa58 when length = 0; failed: strm->msg = "invalid stored block lengths",
   mode = BAD (+0x370), the head; the end: put stored, hold = bits = 0, mode = TYPE, s9 = in_desc, the head). *)
(*                      (A08 speed helper,                                     ):      SPEED EDITION of         's published
   84393681463a1261ea25b1e691bd8cd3. Proof only; no statement changes. In sto_chk_bad, `6: sfo_acc.` (19.1 s) and
   `5: sfo_sok.` (2.9 s) are opened (sfo_acc_o / sfo_sok_o, their first steps word for word) and their per-goal tails
   (`try symexF_acc` / sfo_sok1, word for word) run one goal per sentence, from the highest goal number down; and
   symexF_acc_div gets          's fast form (only the rng fact of the shadow address's base, its side goals over that
   fact alone) before the original tactic, word for word (its three shadow access goals took 4.2 .. 5.2 s each). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface InflateState InflateArms InfBack.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require DAImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.J6S Require Import InflMem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbIn6a IbA_Sto1a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(* A08 speed kit step 6 (            ): lia over Z arithmetic only, the full lia as fallback. is_arithD / keep_arithD =
              's is_arithZ / keep_arith (                     ) plus the \/ case. *)
Local Ltac is_arithD T :=
  lazymatch T with
  | ?A /\ ?B => is_arithD A; is_arithD B
  | ?A \/ ?B => is_arithD A; is_arithD B
  | @eq Z _ _ => idtac
  | ~ (@eq Z _ _) => idtac
  | Z.le _ _ => idtac
  | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac
  | Z.gt _ _ => idtac
  end.
Local Ltac keep_arithD :=
  repeat match goal with
         | H : ?T |- _ =>
             lazymatch type of T with Prop => idtac end;
             tryif is_arithD T then fail else clear H
         end.
Local Ltac lia_k := first [ (keep_arithD; lia) | lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
(* A08 speed kit step 6: D6A/ShadowSym.v's sh_rd / sh_sep word for word, `lia` -> `lia_k` (text-local). *)
Local Ltac sh_rd ::=
  lazymatch goal with
  | |- exists bs, rdn ?segs ?m (zw (?x / 2 ^ 3 + 2147450880)) 1 = Some bs /\ bytes_le_to_Z bs = 0 =>
      first [ match goal with
              | H : shz0 segs m ?P ?len |- _ => apply (sh0_rd segs m P len x H); lia_k
              end
            | match goal with
              | H : StackA.stk_shz0 segs m ?sp ?STK |- _ => apply (stk0_rd segs m sp STK x H); lia_k
              end ]
  end.
Local Ltac sh_sep ::=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); lia_k
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : LayoutA.amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); lia_k
              end
            | match goal with
              | Ha : LayoutA.amem_rng ?a ?n, Hb : LayoutA.amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); lia_k
              end ]
  end.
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
(*           speed edition:          's A08 lever (a08/accdiv_block.v) for the SHADOW access goals of sto_chk_bad,
   text-local: E1/SymEx2F.symexF_acc_div's fast form first (only an rng fact whose base P occurs in the shadow address
   X / 2 ^ 3 + c; its side goals over that fact alone, `clear - H`, in place of LiaTuning's prune, which this text does not
   import), then the original tactic word for word (acc_div_orig). *)
Local Ltac acc_div_orig :=
  lazymatch goal with
  | |- acc_in ?RNG (_, ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  end.
Local Ltac acc_div_fast :=
  lazymatch goal with
  | |- acc_in ?RNG (zw (?X / 2 ^ 3 + _), ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
          lazymatch X with context [P] => idtac end;
          eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
            [exact H | reflexivity | first [ solve [ clear - H; lia ] | lia ]
            | first [ solve [ clear - H; Z.div_mod_to_equations; lia ] | Z.div_mod_to_equations; lia ] ]
      end
  end.
Local Ltac symexF_acc_div ::= first [ acc_div_fast | acc_div_orig ].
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
(*           speed edition: sfo_sok / sfo_acc OPENED (their first steps) and their per-goal tails, word for word, for
   one goal per sentence in sto_chk_bad *)
Local Ltac sfo_sok_o := cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac sfo_sok1 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac sfo_acc_o := unfold accs_ok;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  cbv beta iota; symex_cbn.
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

(* zlib 1.4 (                       , read off                                 ; paths by                      ): the
   check + 0x714 (65535 from frame 136; `bne` to + 0x8ec); the length cell's shadow byte through s4 += s9 (s4 =
   (S + 108) >> 3 at the arm, s9 = SHB); left from frame 392 into s3; length = hold & 0xffff into s8 and stored through
   frame 416 (S + 108); put back into a2 from s6; length = 0 jumps to the end + 0x9e4; else out() from frame 184 into
   s2, out_desc from frame 176 into s6, the copy loop's head + 0x75c. The end: the mode's shadow byte (frame 360), s6 =
   strm (frame 264), hold = bits = 0, mode = TYPE (frame 64 through frame 368), s10 = in() (frame 400), the dispatch
   head + 0x364 (left back to frame 392) to pcb_disp. Bad lengths (+ 0x8ec): the msg (its shadow byte through frame
   192, `lbu`), left into s3, mode = BAD (+ 0x924, BAD from frame 272), s6 = strm, the head. *)
Definition sto_C : Z := (addr! (AddrA.f_inflateBack + 0x75c)).
Definition sto_Z : Z := (addr! (AddrA.f_inflateBack + 0x9e4)).
Definition isC_C : cfg := CFG [] [] [] [sto_C; sto_Z] [].
Definition isD_C : cfg := CFG [] [] [] [pcb_disp] [].

Section Chk.
  Variables (M : word -> option byte) (R : bvmap 5 word) (FA S hold P LF : Z).
  Variable RNG : footprint.
  Hypothesis H9 : getr R 9 = zw FA.
  Hypothesis H26 : getr R 27 = zw hold.
  Hypothesis H25 : getr R 20 = zw ((S + 108) / 2 ^ 3).
  Hypothesis H24 : getr R 25 = zw SHB.
  Hypothesis H22 : getr R 22 = zw P.
  Hypothesis HFA : 0 < FA < 2 ^ 59.
  Hypothesis HS : 0 < S < 2 ^ 59.
  Hypothesis HSa : S mod 16 = 0.
  Hypothesis Hh : 0 <= hold < 2 ^ 64.
  Hypothesis HP : 0 <= P < 2 ^ 63.
  Hypothesis HLF : 0 <= LF < 2 ^ 64.
  Hypothesis DS : S + 7176 <= FA \/ FA + 472 <= S.
  Hypothesis AmS : LayoutA.amem_rng S 7176.
  Hypothesis ZS : shz0 s6a_segs M S 7176.
  Hypothesis C128 : cell s6a_segs M (FA + 136) 8 65535.
  Hypothesis C416 : cell s6a_segs M (FA + 416) 8 (S + 108).
  Hypothesis C392 : cell s6a_segs M (FA + 392) 8 LF.
  Hypothesis Rf : rng RNG FA 472.
  Hypothesis Rs : rng RNG S 7176.
  Hypothesis Rsh : rng RNG (S / 2 ^ 3 + 2147450880) 897.

  Local Ltac pre :=
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 108) AmS AmS ltac:(lia)) as A92;
    pose proof (shadow_of_range (S + 108) ltac:(lia)) as R92; rewrite shadow_of_div in R92; unfold SHB in R92, H24;
    assert (D92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).

  (** passed, length <> 0: to the copy loop's head (zlib 1.4) *)
  Lemma sto_chk_ok : forall (OUTF OD : Z),
    0 <= OUTF < 2 ^ 64 -> 0 <= OD < 2 ^ 64 ->
    Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) = 65535 -> hold mod 2 ^ 16 <> 0 ->
    cell s6a_segs M (FA + 184) 8 OUTF -> cell s6a_segs M (FA + 176) 8 OD ->
    (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw sto_E) M s6a_rom)
                  (mkst R' (zw sto_C) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (hold mod 2 ^ 16))) s6a_rom)
      /\ getr R' 24 = zw (hold mod 2 ^ 16) /\ getr R' 12 = zw P /\ getr R' 19 = zw LF /\ getr R' 18 = zw OUTF
      /\ getr R' 22 = zw OD /\ getr R' 20 = zw ((S + 108) / 2 ^ 3 + SHB)
      /\ (forall q, reg_in q [10; 11; 12; 18; 19; 20; 22; 24; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H25 H24 H22 HFA HS HSa Hh HP HLF DS AmS ZS C128 C416 C392 Rf Rs Rsh.
    intros OUTF OD HO HD Hc Hz C184 C176 W92. pre. unfold sto_E, sto_C. symex_pc_lit.
    symexF_open s6a_segs isC_C 30%nat [false; true; false]
      [RVal (ELit 65535); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]
      [(9, EVar 32%nat); (27, EVar 33%nat); (20, EVar 34%nat); (25, ELit 2147450880); (22, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^57); (35%nat, 2^63); (36%nat, 2^64); (37%nat, 2^63);
       (38%nat, 2^64); (39%nat, 2^64)]
      NoRegions [FA; hold; (S + 108) / 2 ^ 3; P; LF; S + 108; OUTF; OD] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x714))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try side.
    all: try (rewrite Z.lxor_comm; exact Hc). all: try exact Hc. all: try exact Hz.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CHK" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CHK" T end; fail]|].
    split; [symex_reg HR (24%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G24" G end; fail]|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (20%bv : reg) as A; rewrite A; first [reflexivity | match goal with |- ?G => idtac "G20" G end; fail]|].
    fr_done Hfr.
  Qed.

  (** passed, length = 0: to the end (+ 0x9e4 on 1.4) *)
  Lemma sto_chk_ok0 :
    Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) = 65535 -> hold mod 2 ^ 16 = 0 ->
    (forall x : word, S + 108 <= bv_unsigned x < S + 112 -> M x <> None) ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw sto_E) M s6a_rom)
                  (mkst R' (zw sto_Z) (wbytes M (zw (S + 108)) (Z_to_le_bytes 4 (hold mod 2 ^ 16))) s6a_rom)
      /\ getr R' 12 = zw P /\ getr R' 19 = zw LF
      /\ (forall q, reg_in q [10; 11; 12; 19; 20; 24; 27]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H25 H24 H22 HFA HS HSa Hh HP HLF DS AmS ZS C128 C416 C392 Rf Rs Rsh.
    intros Hc Hz W92. pre. unfold sto_E, sto_Z. symex_pc_lit.
    symexF_open s6a_segs isC_C 30%nat [false; true; true]
      [RVal (ELit 65535); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 37%nat)]
      [(9, EVar 32%nat); (27, EVar 33%nat); (20, EVar 34%nat); (25, ELit 2147450880); (22, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^57); (35%nat, 2^63); (36%nat, 2^64); (37%nat, 2^63)]
      NoRegions [FA; hold; (S + 108) / 2 ^ 3; P; LF; S + 108] NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x714))) M s6a_rom) R' HR Hfr Hms.
    6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_rd.
    all: try side.
    all: try (rewrite Z.lxor_comm; exact Hc). all: try exact Hc. all: try exact Hz.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CHK0" G end.
    exists R'. split; [symex_pc_lit; first [exact Hms | match type of Hms with ?T => idtac "HMS-CHK0" T end; fail]|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.

  (** failed: strm->msg = "invalid stored block lengths", mode = BAD, s6 = strm (frame 264), the head (zlib 1.4) *)
  Lemma sto_chk_bad : forall (ZP : Z),
    0 < ZP < 2 ^ 59 -> ZP mod 8 = 0 -> (ZP + 112 <= S \/ S + 7176 <= ZP) -> (ZP + 112 <= FA \/ FA + 472 <= ZP) ->
    LayoutA.amem_rng ZP 112 -> LayoutA.amem_rng FA 472 ->
    Z.lxor (hold / 2 ^ 16) (hold mod 2 ^ 16) <> 65535 ->
    cell s6a_segs M (FA + 192) 8 (shadow_of (ZP + 48)) -> cell s6a_segs M (shadow_of (ZP + 48)) 1 0 ->
    cell s6a_segs M (FA + 200) 8 (ZP + 48) ->
    cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)) -> cell s6a_segs M (shadow_of (S + 8)) 1 0 ->
    cell s6a_segs M (FA + 368) 8 (S + 8) -> cell s6a_segs M (FA + 272) 8 BAD -> cell s6a_segs M (FA + 264) 8 ZP ->
    (forall x : word, ZP + 48 <= bv_unsigned x < ZP + 56 -> M x <> None) ->
    (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
    (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) ->
    rng RNG ZP 112 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
    exists R', mstepsF s6a_segs RNG (mkst R (zw sto_E) M s6a_rom)
                  (mkst R' (zw pcb_disp)
                        (wbytes (wbytes (wbytes M (zw (ZP + 48)) (Z_to_le_bytes 8 AddrA.d_infback____str__2))
                                        (zw (S + 8)) (Z_to_le_bytes 4 BAD))
                                (zw (FA + 392)) (Z_to_le_bytes 8 LF)) s6a_rom)
      /\ getr R' 19 = zw LF /\ getr R' 12 = zw P /\ getr R' 22 = zw ZP
      /\ (forall q, reg_in q [10; 11; 12; 19; 22]%bv = false -> getr R' q = getr R q).
  Proof using H9 H26 H25 H24 H22 HFA HS HSa Hh HP HLF DS AmS ZS C128 C416 C392 Rf Rs Rsh.
    intros ZP HZ HZa DZS DZF AmZ AmF Hc C184 ShZ C192 C368 Sh8 C376 Cbad C264 WZ W8 W392 Rz Rzsh. unfold BAD in Cbad.
    pose proof (shadow_of_range (ZP + 48) ltac:(lia)) as RZ. pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8.
    unfold SHB in RZ, R8, H24.
    pose proof (LayoutA.shadow_apart_or ZP 112 ZP 112 (ZP + 48) AmZ AmZ ltac:(lia)) as AZZ.
    pose proof (LayoutA.shadow_apart_or ZP 112 S 7176 (ZP + 48) AmZ AmS ltac:(lia)) as AZS.
    pose proof (LayoutA.shadow_apart_or ZP 112 FA 472 (ZP + 48) AmZ AmF ltac:(lia)) as AZF.
    pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as ASS.
    pose proof (LayoutA.shadow_apart_or S 7176 ZP 112 (S + 8) AmS AmZ ltac:(lia)) as ASZ.
    pose proof (LayoutA.shadow_apart_or S 7176 FA 472 (S + 8) AmS AmF ltac:(lia)) as ASF.
    assert (D92 : 0 <= (S + 108) / 2 ^ 3 < 2 ^ 57)
      by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
    unfold sto_E, pcb_disp. symex_pc_lit.
    symexF_open s6a_segs isD_C 40%nat [true; true; true; true]
      [RVal (ELit 65535); RVal (EVar 37%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
       RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 16209); RVal (EVar 41%nat)]
      [(9, EVar 32%nat); (27, EVar 33%nat); (20, EVar 34%nat); (25, ELit 2147450880); (22, EVar 35%nat)]
      [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^57); (35%nat, 2^63); (36%nat, 2^64); (37%nat, 2^60);
       (38%nat, 2^60); (39%nat, 2^60); (40%nat, 2^60); (41%nat, 2^60)]
      NoRegions [FA; hold; (S + 108) / 2 ^ 3; P; LF; shadow_of (ZP + 48); ZP + 48; shadow_of (S + 8); S + 8; ZP]
      NoVals F0 F0' RNG
      (mkst R (zw (addr! (AddrA.f_inflateBack + 0x714))) M s6a_rom) R' HR Hfr Hms.
    (* (speed edition) sfo_acc / sfo_sok one goal per sentence (a numgoals        the 15 access goals open at 6 .. 20,
       then the 8 rg goals at 5 .. 12), each closed from the highest number down *)
    6: sfo_acc_o.
    20: try symexF_acc. 19: try symexF_acc. 18: try symexF_acc. 17: try symexF_acc. 16: try symexF_acc.
    15: try symexF_acc. 14: try symexF_acc. 13: try symexF_acc. 12: try symexF_acc. 11: try symexF_acc.
    10: try symexF_acc. 9: try symexF_acc. 8: try symexF_acc. 7: try symexF_acc. 6: try symexF_acc.
    5: sfo_sok_o.
    12: sfo_sok1. 11: sfo_sok1. 10: sfo_sok1. 9: sfo_sok1. 8: sfo_sok1. 7: sfo_sok1. 6: sfo_sok1. 5: sfo_sok1.
    4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
    all: try sh_sep.
    all: try side.
    all: try (rewrite Z.lxor_comm; exact Hc). all: try exact Hc.
    all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-CHKB" G end.
    exists R'. split; [symex_pc_lit; unfold BAD; first [exact Hms | match type of Hms with ?T => idtac "HMS-CHKB" T end; fail]|].
    split; [symex_reg HR (19%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
    split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
  Qed.
End Chk.

(** the end (+ 0x9e4 on 1.4): s6 = strm (frame 264), hold = bits = 0, mode = TYPE (frame 64 through frame 368), s10 =
    in() (frame 400), the dispatch head (left back to frame 392 from s3) *)
Lemma sto_end : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word) (FA S ZP LF : Z),
  getr R 9 = zw FA -> getr R 19 = zw LF ->
  0 < FA < 2 ^ 59 -> 0 < S < 2 ^ 59 -> S mod 16 = 0 -> 0 < ZP < 2 ^ 59 -> 0 <= LF < 2 ^ 64 ->
  (S + 7176 <= FA \/ FA + 472 <= S) -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng FA 472 ->
  cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)) -> cell s6a_segs M (shadow_of (S + 8)) 1 0 ->
  cell s6a_segs M (FA + 368) 8 (S + 8) -> cell s6a_segs M (FA + 64) 8 TYPE -> cell s6a_segs M (FA + 264) 8 ZP ->
  cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) ->
  (forall x : word, S + 8 <= bv_unsigned x < S + 12 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG S 7176 -> rng RNG (S / 2 ^ 3 + 2147450880) 897 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw sto_Z) M s6a_rom)
                (mkst R' (zw pcb_disp)
                      (wbytes (wbytes M (zw (S + 8)) (Z_to_le_bytes 4 TYPE)) (zw (FA + 392)) (Z_to_le_bytes 8 LF))
                      s6a_rom)
    /\ getr R' 27 = zw 0 /\ getr R' 18 = zw 0 /\ getr R' 22 = zw ZP /\ getr R' 26 = zw AddrA.f_ib_in
    /\ (forall q, reg_in q [10; 11; 18; 22; 26; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA S ZP LF H9 H19 HFA HS HSa HZ HLF DS AmS AmF C368 Sh8 C376 Cty C264 C400 W392 W8 Rf Rs Rsh.
  unfold TYPE in Cty.
  pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8. unfold SHB in R8.
  pose proof (LayoutA.shadow_apart_or S 7176 S 7176 (S + 8) AmS AmS ltac:(lia)) as ASS.
  pose proof (LayoutA.shadow_apart_or S 7176 FA 472 (S + 8) AmS AmF ltac:(lia)) as ASF.
  unfold sto_Z, pcb_disp. symex_pc_lit.
  symexF_open s6a_segs isD_C 30%nat [true; true]
    [RVal (EVar 34%nat); RVal (ELit 0); RVal (EVar 36%nat); RVal (EVar 35%nat); RVal (ELit 16191);
     RVal (ELit AddrA.f_ib_in)]
    [(9, EVar 32%nat); (19, EVar 33%nat)]
    [(32%nat, 2^59); (33%nat, 2^64); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^59)]
    NoRegions [FA; LF; shadow_of (S + 8); S + 8; ZP] NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x9e4))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try sh_sep.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-END" G end.
  exists R'. split; [symex_pc_lit; unfold TYPE; first [exact Hms | match type of Hms with ?T => idtac "HMS-END" T end; fail]|].
  split; [symex_reg HR (27%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity| fr_done Hfr].
Qed.
End FXG.
