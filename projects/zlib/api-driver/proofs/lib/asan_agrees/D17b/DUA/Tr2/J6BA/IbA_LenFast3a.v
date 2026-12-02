(* ZIB_A, arm group LEN (g-residue,           ): LEN's fast path on the dsl ASan image, the leg after inflate_fast's
   call (IbA_LenFast2a's lf_post): from the return to the dispatch, with the shadow addresses lf_pre_a left in the
   callee-saved registers (LFREGS).
   zlib 1.4 (unit-d           , read off                                 , path by                      TFTFTFT): from
   the return + 0x15b0: put = a2 = strm->next_out (frame 152 = &next_out; no spill), next = strm->next_in stored to
   NF + 32 (s7), left = s3 = avail_out, have = s5 = avail_in (s2 = &avail_in), hold = s11 (frame 144 = S + 96),
   bits = s2 (frame 160 = S + 104), s6 = strm (`mv s6,s10`), s10 = in() (frame 400, `mv s10,a3`); `j + 0x364`, the
   head: the shadow byte of mode (frame 360), `sd s3,392(s1)` (left to FA + 392) at + 0x374, the dispatch + 0x378.
   1.3.1 (return + 0x15f0) stored put to frame 288 and kept left / have / hold in other registers. *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.J6BA Require Import IbCtx6a IbLib6a IbA_LenFast2a.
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

Local Ltac lia_hd :=
  first [ lia_k
        | match goal with H : lhd ?P |- _ => let A := fresh in assert (A : P) by exact H; lia_k end
        | match goal with H1 : lhd ?P1, H2 : lhd ?P2 |- _ =>
            let A := fresh in let B := fresh in assert (A : P1) by exact H1; assert (B : P2) by exact H2; lia_k end ].
Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?szwrap64_32_small by lia; rewrite ?szwrap64_small by lia; rewrite ?szwrap32_small by lia;
    rewrite ?Z.mod_small by lia; first [ sep_solve | lia_hd ]
  end.
Local Ltac fr_done Hfr := first [exact Hfr | intros q Hq; apply Hfr; eapply reg_in_sub; [| exact Hq]; reflexivity].
Local Ltac sh_sep1 :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450880 + 1 <= _ \/ _ =>
      replace (x / 2 ^ 3 + 2147450880 + 1) with (x / 2 ^ 3 + 2147450881) by lia; sh_sep
  end.
Local Ltac rz := f_equal; rewrite ?szwrap64_32_small by lia; rewrite ?szwrap32_small by lia; rewrite ?Z.mod_small by lia;
  lia.

(* zlib 1.4 (unit-d           ): CP's frame cell (432) is not read on this leg any more (in() is reloaded from
   frame 400); the head's own shadow check of mode (frame 360 = shadow_of (S + 8)) is; the stores are next's slot and
   left's frame slot *)
Lemma lf_post : forall (RNG : footprint) (M : word -> option byte) (R : bvmap 5 word)
    (FA NF ZP S PUT nx left have hold bits : Z),
  getr R 9 = zw FA -> getr R 23 = zw (NF + 32) -> getr R 25 = zw SHB -> LFREGS ZP S R ->
  0 < FA < 2 ^ 59 -> 0 < NF < 2 ^ 47 -> 0 < ZP < 2 ^ 47 -> 0 < S < 2 ^ 47 ->
  0 <= PUT < 2 ^ 63 -> 0 <= nx < 2 ^ 63 -> 0 <= left < 2 ^ 31 -> 0 <= have < 2 ^ 31 -> 0 <= hold < 2 ^ 64 ->
  0 <= bits < 64 ->
  (ZP + 112 <= FA \/ FA + 472 <= ZP) -> (S + 7176 <= FA \/ FA + 472 <= S) ->
  (NF + 40 <= ZP \/ ZP + 112 <= NF + 32) -> (NF + 40 <= S \/ S + 7176 <= NF + 32) ->
  (NF + 40 <= FA \/ FA + 472 <= NF + 32) ->
  LayoutA.amem_rng FA 472 -> LayoutA.amem_rng ZP 112 -> LayoutA.amem_rng S 7176 -> LayoutA.amem_rng NF 64 ->
  shz0 s6a_segs M ZP 112 -> shz0 s6a_segs M S 7176 ->
  cell s6a_segs M (FA + 152) 8 (ZP + 24) -> cell s6a_segs M (FA + 248) 8 (shadow_of ZP) ->
  cell s6a_segs M (FA + 400) 8 AddrA.f_ib_in -> cell s6a_segs M (FA + 144) 8 (S + 96) ->
  cell s6a_segs M (FA + 160) 8 (S + 104) -> cell s6a_segs M (FA + 360) 8 (shadow_of (S + 8)) ->
  cell s6a_segs M (ZP + 24) 8 PUT -> cell s6a_segs M ZP 8 nx -> cell s6a_segs M (ZP + 32) 4 left ->
  cell s6a_segs M (ZP + 8) 4 have -> cell s6a_segs M (S + 96) 8 hold -> cell s6a_segs M (S + 104) 4 bits ->
  (forall x : word, NF + 32 <= bv_unsigned x < NF + 40 -> M x <> None) ->
  (forall x : word, FA + 392 <= bv_unsigned x < FA + 400 -> M x <> None) ->
  rng RNG FA 472 -> rng RNG ZP 112 -> rng RNG S 7176 -> rng RNG (ZP / 2 ^ 3 + 2147450880) 14 ->
  rng RNG (S / 2 ^ 3 + 2147450880) 897 -> rng RNG (NF + 32) 8 ->
  exists R', mstepsF s6a_segs RNG (mkst R (zw lf_A) M s6a_rom)
                (mkst R' (zw pcb_disp) (wbytes (wbytes M (zw (NF + 32)) (Z_to_le_bytes 8 nx)) (zw (FA + 392))
                                               (Z_to_le_bytes 8 left)) s6a_rom)
    /\ getr R' 26 = zw AddrA.f_ib_in /\ getr R' 22 = zw ZP /\ getr R' 19 = zw left /\ getr R' 21 = zw have
    /\ getr R' 27 = zw hold /\ getr R' 18 = zw bits /\ getr R' 12 = zw PUT
    /\ (forall q, reg_in q [10; 11; 12; 13; 18; 19; 21; 22; 26; 27]%bv = false -> getr R' q = getr R q).
Proof.
  intros RNG M R FA NF ZP S PUT nx left have hold bits H9 H23 H25 HL HFA HNF HZP HS Hp Hnx Hl Hhv Hh Hb
    DZF DSF DNZ DNS DNF AmF AmZ AmS AmN ZZ ZS C152 C248 C400 C144 C160 C360 CP24 CP0 CP32 CP8 CS96 CS104 WN WF
    Rf Rz Rs Rzsh Rsh Rn.
  destruct HL as (G18 & G19 & G20 & G22 & G21 & G24 & G26).
  pose proof (shz0_cell s6a_segs M ZP 112 ZP ltac:(lia) ltac:(lia) ltac:(lia) ZZ ltac:(lia)) as ShZ.
  pose proof (shz0_cell s6a_segs M S 7176 (S + 8) ltac:(lia) ltac:(lia) ltac:(lia) ZS ltac:(lia)) as Sh8.
  pose proof (shadow_of_range ZP ltac:(lia)) as RZ. pose proof (shadow_of_range (S + 8) ltac:(lia)) as R8.
  unfold SHB in RZ, R8, H25.
  pose proof (LayoutA.shadow_apart_or ZP 112 FA 472 ZP AmZ AmF ltac:(lia)) as AZF.
  pose proof (LayoutA.shadow_apart_or ZP 112 NF 64 ZP AmZ AmN ltac:(lia)) as AZN.
  pose proof (LayoutA.shadow_apart_or S 7176 FA 472 (S + 8) AmS AmF ltac:(lia)) as A8F.
  pose proof (LayoutA.shadow_apart_or S 7176 NF 64 (S + 8) AmS AmN ltac:(lia)) as A8N.
  assert (B24 : 0 <= (ZP + 24) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (B32 : 0 <= (ZP + 32) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (B8 : 0 <= (ZP + 8) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (B80 : 0 <= (S + 96) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  assert (B88 : 0 <= (S + 104) / 2 ^ 3 < 2 ^ 57) by (split; [apply Z.div_pos; lia | apply Z.div_lt_upper_bound; lia]).
  let hide H := (let T := type of H in change (lhd T) in H) in
  hide DZF; hide DSF; hide DNZ; hide DNS; hide DNF; hide AZF; hide AZN; hide A8F; hide A8N.
  unfold lf_A, pcb_disp. symex_pc_lit.
  symexF_open s6a_segs lfD_C 60%nat [true; false; true; false; true; false; true]
    [RVal (ELit 0); RVal (ELit 0); RVal (EVar 41%nat); RVal (EVar 42%nat); RVal (EVar 43%nat); RVal (ELit 0);
     RVal (EVar 44%nat); RVal (EVar 45%nat); RVal (ELit 0); RVal (ELit 0); RVal (EVar 46%nat); RVal (EVar 47%nat);
     RVal (ELit 0); RVal (EVar 48%nat); RVal (EVar 49%nat); RVal (EVar 50%nat); RVal (EVar 51%nat);
     RVal (EVar 52%nat); RVal (ELit 0)]
    [(9, EVar 32%nat); (23, EVar 33%nat); (25, ELit 2147450880); (19, EVar 34%nat); (20, EVar 35%nat);
     (22, EVar 36%nat); (21, EVar 37%nat); (24, EVar 38%nat); (26, EVar 39%nat); (18, EVar 40%nat)]
    [(32%nat, 2^59); (33%nat, 2^48); (34%nat, 2^60); (35%nat, 2^60); (36%nat, 2^60); (37%nat, 2^60);
     (38%nat, 2^60); (39%nat, 2^48); (40%nat, 2^48); (41%nat, 2^48); (42%nat, 2^63); (43%nat, 2^60);
     (44%nat, 2^63); (45%nat, 2^31); (46%nat, 2^60); (47%nat, 2^31); (48%nat, 2^48); (49%nat, 2^64);
     (50%nat, 2^48); (51%nat, 64); (52%nat, 2^60)]
    NoRegions [FA; NF + 32; (ZP + 24) / 2 ^ 3 + 2147450880; (ZP + 32) / 2 ^ 3 + 2147450880;
               (ZP + 8) / 2 ^ 3 + 2147450880; (S + 96) / 2 ^ 3 + 2147450880; (S + 104) / 2 ^ 3 + 2147450880;
               ZP; ZP + 8; ZP + 24; PUT; shadow_of ZP; nx; left; AddrA.f_ib_in; have; S + 96; hold; S + 104; bits;
               shadow_of (S + 8)]
    NoVals F0 F0' RNG
    (mkst R (zw (addr! (AddrA.f_inflateBack + 0x15b0))) M s6a_rom) R' HR Hfr Hms.
  6: sfo_acc. 5: sfo_sok. 4: sfo_fb. 3: sfo_vb. 2: sfo_pins. 1: sfo_sc.
  all: try sh_rd.
  all: try sh_sep.
  all: try sh_sep1.
  all: try side.
  all: lazymatch goal with |- @ex _ _ => idtac | |- ?G => idtac "LEFT-LFP" G end.
  exists R'.
  split; [symex_pc_lit; rewrite ?szwrap64_32_small in Hms by lia; rewrite ?szwrap32_small in Hms by lia;
          first [exact Hms | match type of Hms with ?T => idtac "HMS-LFP" T end; fail]|].
  split; [symex_reg HR (26%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (22%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (19%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
  split; [symex_reg HR (21%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
  split; [symex_reg HR (27%bv : reg) as A; rewrite A; reflexivity|].
  split; [symex_reg HR (18%bv : reg) as A; rewrite A; first [reflexivity | rz]|].
  split; [symex_reg HR (12%bv : reg) as A; rewrite A; reflexivity|].
  fr_done Hfr.
Qed.
End FXG.
