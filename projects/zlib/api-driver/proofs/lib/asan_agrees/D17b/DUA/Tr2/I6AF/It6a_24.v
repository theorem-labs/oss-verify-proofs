(*      SPEED EDITION (           ,           , proof only, statements SAME): text-local open split with the six assertions closed last first, a context-cut access closer, one access / stack-region / cell-read / slot goal per sentence; zify flag line #[local] from the start (           ) *)
(* I6AF (       ,           ,          ): the footprint-form copy of        's               (       ,         ). *)
(*         (ASan (B),           ): ASan inflate_table, the return path (+0xab8 .. ret). The frame's shadow first gets
   f8 over count / offs, F + 0 the retired magic [a1115]; then either (fake frame, s2 = F) f5 over the frame's 32
   shadow bytes and 0 into its slot flag (whose address is F + 248's word), or (real stack, s2 = 0) zeros over the
   frame's 20 shadow bytes; then ra, s0 .. s11 come back from the save area at s0 - 224 and the function returns. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.I6AF Require Import ItCtxa It6a_23.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
(*               (helper for            ;     , text-local): symexF's access goals by the RIGHT footprint fact first,
   through E1/SymEx2F's documented hook symexF_acc_hook0 (#[local] ::=, importers keep the engine's own fail): an access
   whose address holds a fact's variable base (s1, F, S) uses that fact; else the image fact (a literal base); shadow
   bytes the same way among the shadow facts. A lia over a WRONG fact is unprovable, and unprovable xlia runs were the
   cost (one access 28 s in a      ). When the hook fails, symexF_acc's own search runs as before. *)
Local Ltac acc_base x := lazymatch x with | ?v + _ => acc_base v | ?v - _ => acc_base v | ?v => v end.
Local Ltac acc_lit z := lazymatch z with | Zpos _ => idtac | Z0 => idtac end.
(* a division by a literal in the GOAL only (innermost first): its quotient and remainder become fresh variables with
   x = d * q + r and 0 <= r < d, then lia. This text turns lia's own division handling off (its line 26), and
   Z.div_mod_to_equations rewrites every division of the whole context; a lia that fails first was wasted time. *)
Local Ltac dlia :=
  repeat match goal with
         | |- context [?X / ?d] =>
             lazymatch d with 2 ^ _ => idtac | Zpos _ => idtac end;
             lazymatch X with context [_ / _] => fail | _ => idtac end;
             generalize (Z.div_mod X d ltac:(lia)) (Z.mod_pos_bound X d ltac:(lia));
             generalize (X mod d); generalize (X / d); intros
         end;
  lia.
Local Ltac acc_side := lazymatch goal with |- context [_ / _] => dlia | |- _ => lia end.
#[local] Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
    lazymatch a with
    | zw (?X / 2 ^ 3 + ?c) =>
        first [ match goal with
                | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                    let b := acc_base P in is_var b; lazymatch X with context [b] => idtac end;
                    eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
                      [exact H | reflexivity | acc_side | acc_side]
                end
              | match goal with
                | H : rng RNG (?P / 2 ^ 3 + c) ?len |- _ =>
                    let b := acc_base P in acc_lit b;
                    eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
                      [exact H | reflexivity | acc_side | acc_side]
                end ]
    | zw ?A =>
        first [ match goal with
                | H : rng RNG ?lo ?len |- _ =>
                    lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
                    let b := acc_base lo in is_var b; lazymatch A with context [b] => idtac end;
                    eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | acc_side | acc_side]
                end
              | match goal with
                | H : rng RNG ?lo ?len |- _ =>
                    lazymatch lo with _ / 2 ^ 3 + _ => fail | _ => idtac end;
                    let b := acc_base lo in acc_lit b;
                    eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | acc_side | acc_side]
                end ]
    end
  end.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Lemma wbytes1_hit : forall m (a : word) b, wbytes m a [b] a = Some b.
Proof. intros m a b. cbn [wbytes]. rewrite bv_eqb_refl. reflexivity. Qed.

Definition ep_clob : list reg := [1; 2; 8; 9; 11; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.
Definition ep_kept : list reg := [1; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv.

Section Epi.
Context {usp : Z} {regs0 : bvmap 5 word} {ra : word}.
Hypothesis Husp : ATOP + 4096 <= usp - 4496 /\ usp <= 2 ^ 47 /\ usp mod 16 = 0.
Hypothesis H1 : getr regs0 1 = ra.
Hypothesis Hret : ret_ok ra.
Context {RNG : footprint}.

Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : getr ?rs ?i = zw _ |- getr ?rs ?i = zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac cell_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m ?b n ?x |- _ =>
          replace a with b by lia; eapply (cell_read_at sg m b n x v H);
          rewrite ?Z.mod_small by lia; first [reflexivity | lia]
      end
  end.
Local Ltac slotm :=
  repeat (first [ apply cell_write_same_eq; [mlia | first [reflexivity | f_equal; mlia] | mlia | cbn; mlia]
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; mlia | cbn; mlia | mlia | cbn; mlia | cbn; mlia] ]).
Local Ltac agree_tac :=
  repeat (apply agree_out_wbytes;
          [| mlia
           | rewrite ?length_Z_to_le_bytes; cbn; mlia
           | intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; mlia ]);
  apply agree_out_refl.
(* the same with plain lia, once the frame's shadow base F / 2^3 is a named atom D (perf: 10x fewer seconds) *)
Local Ltac slotl :=
  repeat (first [ apply cell_write_same_eq; [lia | first [reflexivity | f_equal; lia] | lia | cbn; lia]
                | apply cell_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | cbn; lia | lia | cbn; lia | cbn; lia] ]).
Local Ltac agree_l :=
  repeat (apply agree_out_wbytes;
          [| lia
           | rewrite ?length_Z_to_le_bytes; cbn; lia
           | intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply agree_out_refl.
Local Ltac saved_destr HS :=
  unfold SAVEDi in HS; cbv beta zeta in HS;
  let rec go H := first [ apply fcells_cons_inv in H as [?C H]; go H | idtac ] in go HS.
Local Ltac kept_tac HR :=
  intros k Hk; unfold ep_kept in Hk; cbn in Hk;
  repeat (destruct Hk as [<-|Hk]; [lazymatch goal with |- getr _ ?n = _ =>
                                     let Q := fresh in symex_reg HR n as Q; rewrite Q; first [reflexivity | apply zw_u] end|]);
  destruct Hk.

(* the fake frame: s2 = F <> 0, its flag's address FL in the frame's last word *)
(*      (           ): TEXT-LOCAL symexF_open = E1/SymEx2F.symexF word for word, except that its six assertions (Hsc, Hpins,
   Hvb, Hfb, Hsok, Hacc) are left OPEN (branch idtac); the main branch finishes in the same sentence. Goals after it: 1 sc,
   2 pins, 3 vb, 4 fb, 5 sok, 6 acc, 7 the main goal. Close them LAST FIRST with the branch tactics word for word:
   6: obF_acc. 5: obF_sok. 4: obF_fb. 3: obF_vb. 2: obF_pins. 1: obF_sc. The engine is unchanged (    (1)). *)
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
Local Ltac obF_acc0 :=
  unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]; cbv beta iota; symex_cbn; try symexF_acc.
(* the access goals after one context cut (Z arithmetic and rng facts only), the plain closer as the fallback *)
Local Ltac ob_isZ T :=
  lazymatch T with
  | ?A /\ ?B => ob_isZ A; ob_isZ B
  | @eq Z _ _ => idtac | ~ (@eq Z _ _) => idtac | Z.le _ _ => idtac | Z.lt _ _ => idtac
  | Z.ge _ _ => idtac | Z.gt _ _ => idtac | rng _ _ _ => idtac
  end.
Local Ltac ob_keep :=
  repeat match goal with
         | H : ?T |- _ => lazymatch type of T with Prop => idtac end; tryif ob_isZ T then fail else clear H
         end.
Local Ltac obF_acc := first [ solve [ ob_keep; obF_acc0 ] | obF_acc0 ].
(*      (           ): one goal per sentence for the access / stack-region assertions (                   ): the
   per-goal parts of obF_acc and obF_sok *)
Local Ltac obA1 :=
  first [ solve [ ob_keep; cbv beta iota; symex_cbn; symexF_acc ] | (cbv beta iota; symex_cbn; try symexF_acc) ].
Local Ltac obS1 :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Lemma blk_EPf : forall regs m F FL,
  getr regs 8 = zw usp -> getr regs 18 = zw F -> getr regs 26 = zw (F / 2 ^ 3 + 2147450880) -> getr regs 27 = zw F ->
  0 < F -> F mod 64 = 0 -> F + 256 <= ATOP -> (F + 256 <= 0x7fff7000 \/ 0x10007fff8000 <= F) -> 4096 <= FL < ATOP ->
  fcells s6a_segs (usp - 224) m (SAVEDi regs0) -> cell s6a_segs m (F + 248) 8 FL ->
  (forall x : word, F <= bv_unsigned x < F + 8 -> m x <> None) ->
  (forall x : word, F / 2 ^ 3 + 2147450880 <= bv_unsigned x < F / 2 ^ 3 + 2147450880 + 32 -> m x <> None) ->
  (forall x : word, FL <= bv_unsigned x < FL + 1 -> m x <> None) ->
  rng RNG (usp - 4496) 4496 -> rng RNG F 256 -> rng RNG (F / 2 ^ 3 + 2147450880) 32 -> rng RNG FL 1 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0xac4)) : word) m s6a_rom) (mkst R ra m' s6a_rom)
    /\ getr R 2 = zw usp /\ (forall k, In k ep_kept -> getr R k = getr regs0 k)
    /\ (forall r, reg_in r ep_clob = false -> getr R r = getr regs r)
    /\ agree_out [(F, 8); (F / 2 ^ 3 + 2147450880, 32); (FL, 1)] m m' /\ (forall x, m x <> None -> m' x <> None)
    /\ m' (Z_to_bv 64 FL) = Some (Z_to_bv 8 0).
Proof.
  intros regs m F FL H8 H18 H26 H27 HF0 HF64 HF1 HFw HFL HS HC WF WSh WFL FpU FpF FpFs FpL.
  pose proof ATOP_range as HAT. unfold ATOP_MIN, ATOP_MAX in HAT.
  assert (HD : 0 <= F / 2 ^ 3 <= 2 ^ 44) by (change (2 ^ 3) with 8; mlia).
  assert (Hu : forall k, 0 <= bv_unsigned (getr regs0 k) < 2 ^ 64) by (intros k; apply (u64_range (getr regs0 k))).
  pose proof (Hu 1%bv). pose proof (Hu 8%bv). pose proof (Hu 9%bv). pose proof (Hu 18%bv). pose proof (Hu 19%bv).
  pose proof (Hu 20%bv). pose proof (Hu 21%bv). pose proof (Hu 22%bv). pose proof (Hu 23%bv).
  pose proof (Hu 24%bv). pose proof (Hu 25%bv). pose proof (Hu 26%bv). pose proof (Hu 27%bv). clear Hu.
  saved_destr HS.
  symexF_open s6a_segs (CFG [] [] [EVar 35%nat] [] []) 80%nat [false]
    [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
     RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat);
     RVal (EVar 46%nat); RVal (EVar 47%nat)]
    [(8, EVar 32%nat); (18, EVar 33%nat); (27, EVar 33%nat); (26, EAdd (EShr (EVar 33%nat) 3) (ELit 2147450880))]
    [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63);
     (35%nat, 2^64); (36%nat, 2^64); (37%nat, 2^64); (38%nat, 2^64); (39%nat, 2^64); (40%nat, 2^64); (41%nat, 2^64);
     (42%nat, 2^64); (43%nat, 2^64); (44%nat, 2^64); (45%nat, 2^64); (46%nat, 2^64); (47%nat, 2^64)] NoRegions
    [usp; F; FL;
     bv_unsigned (getr regs0 1%bv); bv_unsigned (getr regs0 8%bv); bv_unsigned (getr regs0 9%bv); bv_unsigned (getr regs0 18%bv);
     bv_unsigned (getr regs0 19%bv); bv_unsigned (getr regs0 20%bv); bv_unsigned (getr regs0 21%bv); bv_unsigned (getr regs0 22%bv);
     bv_unsigned (getr regs0 23%bv); bv_unsigned (getr regs0 24%bv); bv_unsigned (getr regs0 25%bv); bv_unsigned (getr regs0 26%bv);
     bv_unsigned (getr regs0 27%bv)] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_table + 0xac4)) : word) m s6a_rom) R HR Hfr Hms.
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]).
  61: obA1.
  60: obA1.
  59: obA1.
  58: obA1.
  57: obA1.
  56: obA1.
  55: obA1.
  54: obA1.
  53: obA1.
  52: obA1.
  51: obA1.
  50: obA1.
  49: obA1.
  48: obA1.
  47: obA1.
  46: obA1.
  45: obA1.
  44: obA1.
  43: obA1.
  42: obA1.
  41: obA1.
  40: obA1.
  39: obA1.
  38: obA1.
  37: obA1.
  36: obA1.
  35: obA1.
  34: obA1.
  33: obA1.
  32: obA1.
  31: obA1.
  30: obA1.
  29: obA1.
  28: obA1.
  27: obA1.
  26: obA1.
  25: obA1.
  24: obA1.
  23: obA1.
  22: obA1.
  21: obA1.
  20: obA1.
  19: obA1.
  18: obA1.
  17: obA1.
  16: obA1.
  15: obA1.
  14: obA1.
  13: obA1.
  12: obA1.
  11: obA1.
  10: obA1.
  9: obA1.
  8: obA1.
  7: obA1.
  6: obA1.
  5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I).
  42: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  41: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  40: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  39: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  38: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  37: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  36: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  35: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  34: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  33: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  32: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  31: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  30: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  29: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  28: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  27: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  26: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  25: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  24: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  23: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  22: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  21: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  20: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  19: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  18: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  17: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  16: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  15: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  14: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  13: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  12: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  11: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  10: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  9: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  8: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  7: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  6: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  5: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try side.
  15: try cell_rd.
  14: try cell_rd.
  13: try cell_rd.
  12: try cell_rd.
  11: try cell_rd.
  10: try cell_rd.
  9: try cell_rd.
  8: try cell_rd.
  7: try cell_rd.
  6: try cell_rd.
  5: try cell_rd.
  4: try cell_rd.
  3: try cell_rd.
  2: try cell_rd.
  1: try cell_rd.
  all: try mlia.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "EPF-LEFT" G end.
  rewrite H1 in Hms.
  exists R; eexists; split; [exact Hms|].
  symex_reg HR (2%bv : reg) as A2.
  split; [rewrite A2; f_equal; lia|].
  split; [kept_tac HR|].
  split; [intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity|].
  assert (HD8 : 8 * (F / 2 ^ 3) <= F < 8 * (F / 2 ^ 3) + 8) by (change (2 ^ 3) with 8; mlia).
  set (D := F / 2 ^ 3) in *. clearbody D.
  split; [agree_l|].
  split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
  match goal with |- wbytes ?mm (zw ?a) ?bs (Z_to_bv 64 FL) = _ =>
    change (Z_to_bv 64 FL) with (zw FL); replace a with FL by lia end.
  apply wbytes1_hit.
Qed.

(* the real stack: s2 = 0, the frame F' at s1 - 160 *)
Lemma blk_EPr : forall regs m F,
  getr regs 8 = zw usp -> getr regs 18 = zw 0 -> getr regs 26 = zw (F / 2 ^ 3 + 2147450880) -> getr regs 27 = zw F ->
  ATOP + 4096 <= F -> F + 160 <= usp - 224 -> F mod 32 = 0 ->
  fcells s6a_segs (usp - 224) m (SAVEDi regs0) ->
  (forall x : word, F <= bv_unsigned x < F + 8 -> m x <> None) ->
  (forall x : word, F / 2 ^ 3 + 2147450880 <= bv_unsigned x < F / 2 ^ 3 + 2147450880 + 20 -> m x <> None) ->
  rng RNG (usp - 4496) 4496 -> rng RNG F 160 -> rng RNG (F / 2 ^ 3 + 2147450880) 20 ->
  exists R m', mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_inflate_table + 0xac4)) : word) m s6a_rom) (mkst R ra m' s6a_rom)
    /\ getr R 2 = zw usp /\ (forall k, In k ep_kept -> getr R k = getr regs0 k)
    /\ (forall r, reg_in r ep_clob = false -> getr R r = getr regs r)
    /\ agree_out [(F, 8); (F / 2 ^ 3 + 2147450880, 20)] m m' /\ (forall x, m x <> None -> m' x <> None)
    /\ (forall i, 0 <= i < 20 -> cell s6a_segs m' (F / 2 ^ 3 + 2147450880 + i) 1 0).
Proof.
  intros regs m F H8 H18 H26 H27 HF0 HF1 HF32 HS WF WSh FpU FpF FpFs.
  pose proof ATOP_range as HAT. unfold ATOP_MIN, ATOP_MAX in HAT.
  assert (HD : 0 <= F / 2 ^ 3 <= 2 ^ 44) by (change (2 ^ 3) with 8; mlia).
  assert (Hu : forall k, 0 <= bv_unsigned (getr regs0 k) < 2 ^ 64) by (intros k; apply (u64_range (getr regs0 k))).
  pose proof (Hu 1%bv). pose proof (Hu 8%bv). pose proof (Hu 9%bv). pose proof (Hu 18%bv). pose proof (Hu 19%bv).
  pose proof (Hu 20%bv). pose proof (Hu 21%bv). pose proof (Hu 22%bv). pose proof (Hu 23%bv).
  pose proof (Hu 24%bv). pose proof (Hu 25%bv). pose proof (Hu 26%bv). pose proof (Hu 27%bv). clear Hu.
  saved_destr HS.
  symexF_open s6a_segs (CFG [] [] [EVar 34%nat] [] []) 80%nat [true]
    [RVal (EVar 34%nat); RVal (EVar 35%nat); RVal (EVar 36%nat); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat);
     RVal (EVar 40%nat); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (EVar 44%nat); RVal (EVar 45%nat);
     RVal (EVar 46%nat)]
    [(8, EVar 32%nat); (18, ELit 0); (27, EVar 33%nat); (26, EAdd (EShr (EVar 33%nat) 3) (ELit 2147450880))]
    [(32%nat, 2^63); (33%nat, 2^63);
     (34%nat, 2^64); (35%nat, 2^64); (36%nat, 2^64); (37%nat, 2^64); (38%nat, 2^64); (39%nat, 2^64); (40%nat, 2^64);
     (41%nat, 2^64); (42%nat, 2^64); (43%nat, 2^64); (44%nat, 2^64); (45%nat, 2^64); (46%nat, 2^64)] NoRegions
    [usp; F;
     bv_unsigned (getr regs0 1%bv); bv_unsigned (getr regs0 8%bv); bv_unsigned (getr regs0 9%bv); bv_unsigned (getr regs0 18%bv);
     bv_unsigned (getr regs0 19%bv); bv_unsigned (getr regs0 20%bv); bv_unsigned (getr regs0 21%bv); bv_unsigned (getr regs0 22%bv);
     bv_unsigned (getr regs0 23%bv); bv_unsigned (getr regs0 24%bv); bv_unsigned (getr regs0 25%bv); bv_unsigned (getr regs0 26%bv);
     bv_unsigned (getr regs0 27%bv)] NoVals F0 F0' RNG
    (mkst regs ((waddr! (AddrA.f_inflate_table + 0xac4)) : word) m s6a_rom) R HR Hfr Hms.
  6: (unfold accs_ok; repeat first [ apply Forall_nil | apply Forall_cons ]).
  47: obA1.
  46: obA1.
  45: obA1.
  44: obA1.
  43: obA1.
  42: obA1.
  41: obA1.
  40: obA1.
  39: obA1.
  38: obA1.
  37: obA1.
  36: obA1.
  35: obA1.
  34: obA1.
  33: obA1.
  32: obA1.
  31: obA1.
  30: obA1.
  29: obA1.
  28: obA1.
  27: obA1.
  26: obA1.
  25: obA1.
  24: obA1.
  23: obA1.
  22: obA1.
  21: obA1.
  20: obA1.
  19: obA1.
  18: obA1.
  17: obA1.
  16: obA1.
  15: obA1.
  14: obA1.
  13: obA1.
  12: obA1.
  11: obA1.
  10: obA1.
  9: obA1.
  8: obA1.
  7: obA1.
  6: obA1.
  5: (cbn [rg_goals]; repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I).
  28: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  27: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  26: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  25: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  24: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  23: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  22: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  21: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  20: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  19: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  18: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  17: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  16: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  15: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  14: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  13: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  12: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  11: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  10: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  9: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  8: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  7: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  6: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  5: (lazymatch goal with |- rg_goal _ _ _ _ => obS1 | _ => idtac end).
  4: obF_fb.
  3: obF_vb.
  2: obF_pins.
  1: obF_sc.
  all: try side.
  14: try cell_rd.
  13: try cell_rd.
  12: try cell_rd.
  11: try cell_rd.
  10: try cell_rd.
  9: try cell_rd.
  8: try cell_rd.
  7: try cell_rd.
  6: try cell_rd.
  5: try cell_rd.
  4: try cell_rd.
  3: try cell_rd.
  2: try cell_rd.
  1: try cell_rd.
  all: try mlia.
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "EPR-LEFT" G end.
  rewrite H1 in Hms.
  exists R; eexists; split; [exact Hms|].
  symex_reg HR (2%bv : reg) as A2.
  split; [rewrite A2; f_equal; lia|].
  split; [kept_tac HR|].
  split; [intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity|].
  assert (HD8 : 8 * (F / 2 ^ 3) = F) by (change (2 ^ 3) with 8; mlia).
  set (D := F / 2 ^ 3) in *. clearbody D.
  split; [agree_l|].
  split; [intros x Hx; repeat apply wbytes_grows; exact Hx|].
  intros i Hi.
  assert (Ei : i = 0 \/ i = 1 \/ i = 2 \/ i = 3 \/ i = 4 \/ i = 5 \/ i = 6 \/ i = 7 \/ i = 8 \/ i = 9 \/ i = 10 \/ i = 11
               \/ i = 12 \/ i = 13 \/ i = 14 \/ i = 15 \/ i = 16 \/ i = 17 \/ i = 18 \/ i = 19) by lia.
  repeat match goal with H : 0 <= bv_unsigned (getr regs0 _) < 2 ^ 64 |- _ => clear H end.
  repeat (destruct Ei as [Ei|Ei]; [subst i|]).
  all: try subst i.
  2: slotl.
  1: slotl.
  2: slotl.
  1: slotl.
  2: slotl.
  1: slotl.
  2: slotl.
  1: slotl.
  2: slotl.
  1: slotl.
  2: slotl.
  1: slotl.
  2: slotl.
  1: slotl.
  2: slotl.
  1: slotl.
  2: slotl.
  1: slotl.
  2: slotl.
  1: slotl.
Qed.
End Epi.
End FXG.
