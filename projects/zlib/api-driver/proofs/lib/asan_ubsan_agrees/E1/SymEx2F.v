(* E1/SymEx2F (g-residue,           ;          , option (i)): SymEx2's footprint mode. A symex run gives mstepsF over
   any footprint RNG that covers each load and store the run makes; SymEx2.v and SymEx2Tac.v are unchanged, so plain
   symex stays as it is. A symex run takes only 4-byte instructions, and of those only Load and Store touch memory: one
   access each, (rs1 + imm, width). The instruction fetch is not an access. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk SymExec.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac.
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Import ListNotations.
Local Open Scope Z_scope.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(** the instructions a symex run steps *)
Definition sx_supported (i : instr) : bool :=
  match i with
  | OpImm _ _ _ _ | ShiftImm _ _ _ _ | Op _ _ _ _ | OpImm32 _ _ _ | ShiftImm32 _ _ _ _ | Op32 _ _ _ _
  | Mul _ _ _ _ | Mul32 _ _ _ _ | Lui _ _ | Auipc _ _ | Jal _ _ | Jalr _ _ _ | Load _ _ _ _ _ | Store _ _ _ _
  | Branch _ _ _ _ => true
  | _ => false
  end.

(** their memory accesses: one for a load or a store, at rs1 + imm *)
Definition conc_accs (regs : bvmap 5 word) (i : instr) : list memory_access :=
  match i with
  | Load sz _ _ rs imm => [(v_addi (getr regs rs) (bv_signed imm), msize_bytes sz)]
  | Store sz rs1 _ imm => [(v_addi (getr regs rs1) (bv_signed imm), msize_bytes sz)]
  | _ => []
  end.

Lemma step_accs_eq : forall segs regs pc mem rom w i r,
  fetch_word segs pc = Some w -> is_ecall w = false -> decode_any w = Some (i, 4%Z) -> sx_supported i = true ->
  RiscvSemantics.step_accesses segs (mkst regs pc mem rom) = MachineOk r ->
  accessed_ranges _ r = conc_accs regs i.
Proof.
  intros segs regs pc mem rom w i r Hf He Hd Hs. revert r.
  step_pipeline Hf He Hd.
  intros r E.
  destruct i; try discriminate Hs; cbv beta iota zeta in E.
  all: try (injection E as <-; reflexivity).
  - (* Load *)
    destruct sz; cbv beta iota zeta in E;
      (destruct (ov_read_bytes segs mem _ _) as [bs|]; [|destruct (range_meets_vvar segs _ _); discriminate E]);
      cbv beta iota zeta in E; injection E as <-; cbn [accessed_ranges conc_accs];
      unfold getr; rewrite ?bv_eqb0_is_x0, b_addsext; reflexivity.
  - (* Store *)
    destruct sz; cbv beta iota zeta in E;
      (destruct (store_ok segs mem _ _); [|discriminate E]);
      cbv beta iota zeta in E; injection E as <-; cbn [accessed_ranges conc_accs];
      unfold getr; rewrite ?bv_eqb0_is_x0, b_addsext; reflexivity.
Qed.

(** a step of a symex run, with its accesses *)
Lemma step_accs : forall segs regs pc mem rom w i ms',
  fetch_word segs pc = Some w -> is_ecall w = false -> decode_any w = Some (i, 4%Z) -> sx_supported i = true ->
  RiscvSemantics.step segs (mkst regs pc mem rom) = MachineOk ms' ->
  RiscvSemantics.step_accesses segs (mkst regs pc mem rom) = MachineOk (mkAccessReport _ ms' (conc_accs regs i)).
Proof.
  intros segs regs pc mem rom w i ms' Hf He Hd Hs Hst.
  unfold RiscvSemantics.step in Hst.
  destruct (RiscvSemantics.step_accesses segs (mkst regs pc mem rom)) as [r| |] eqn:E; try discriminate Hst.
  cbn [drop_access_report] in Hst. injection Hst as Hst.
  rewrite <- (step_accs_eq segs regs pc mem rom w i r Hf He Hd Hs E), <- Hst.
  destruct r. reflexivity.
Qed.

(** ** The run's symbolic accesses, along the path run takes *)
Definition sym_accs (ss : sym_state) (i : instr) : list (expr * Z * nat) :=
  match i with
  | Load sz _ _ rs imm =>
      let '(s, k) := lin (mkAdd (sr_get (s_regs ss) rs) (ELit (bv_signed imm))) in [(s, k, msize_bytes sz)]
  | Store sz rs1 _ imm =>
      let '(s, k) := lin (mkAdd (sr_get (s_regs ss) rs1) (ELit (bv_signed imm))) in [(s, k, msize_bytes sz)]
  | _ => []
  end.

Fixpoint run_accs (segs : list Segment) (C : cfg) (fuel : nat) (first : bool) (dirs : list bool)
                  (rds : list (option expr)) (ss : sym_state) : list (expr * Z * nat) :=
  match fuel with
  | O => []
  | S f =>
      match s_pc ss with
      | ELit pz =>
          if negb first && existsb (Z.eqb pz) (c_stops C) then [] else
          match fetch_word segs (Z_to_bv 64 pz) with
          | None => []
          | Some w =>
              if is_ecall w then [] else
              match decode_any w with
              | None => []
              | Some (i, sz) =>
                  if negb (Z.eqb sz 4) then [] else
                  match i with
                  | Branch c rs1 rs2 imm =>
                      match dirs with
                      | [] => []
                      | t :: dirs' =>
                          run_accs segs C f false dirs' rds
                            (SS (ELit (if t then pz + bv_signed imm else pz + 4))
                                (s_regs ss) (s_log ss) (s_next ss) (s_vb ss)
                                (s_flat ss) (s_dj ss) (s_sok ss) (s_rd ss))
                      end
                  | _ =>
                      match step C i ss rds with
                      | Some (ss', _, rds') => sym_accs ss i ++ run_accs segs C f false dirs rds' ss'
                      | None => []
                      end
                  end
              end
          end
      | _ => []
      end
  end.

(** every symbolic access, at its denotation, is in the footprint *)
Definition accs_ok (RNG : footprint) (E : venv) (l : list (expr * Z * nat)) : Prop :=
  Forall (fun a => let '(s, k, n) := a in acc_in RNG (zw (ed E s + k), n)) l.

Lemma accs_ok_app : forall RNG E l1 l2, accs_ok RNG E (l1 ++ l2) -> accs_ok RNG E l1 /\ accs_ok RNG E l2.
Proof. intros RNG E l1 l2 H. unfold accs_ok in *. apply Forall_app in H. exact H. Qed.

(* a step's concrete accesses are its symbolic ones, at their denotation *)
Lemma accs_match : forall RNG E ss regs i,
  regs_ok E (s_regs ss) regs -> accs_ok RNG E (sym_accs ss i) -> Forall (acc_in RNG) (conc_accs regs i).
Proof.
  intros RNG E ss regs i Hregs Ha.
  destruct i; cbn [sym_accs conc_accs] in *; try exact (Forall_nil _).
  - destruct (lin (mkAdd (sr_get (s_regs ss) rs1) (ELit (bv_signed imm)))) as [s k] eqn:Hl.
    inversion Ha as [|a l Ha1 _]; subst. constructor; [|exact (Forall_nil _)].
    rewrite <- (lin_addr E _ _ _ _ _ Hl (Hregs rs1)). exact Ha1.
  - destruct (lin (mkAdd (sr_get (s_regs ss) rs1) (ELit (bv_signed imm)))) as [s k] eqn:Hl.
    inversion Ha as [|a l Ha1 _]; subst. constructor; [|exact (Forall_nil _)].
    rewrite <- (lin_addr E _ _ _ _ _ Hl (Hregs rs1)). exact Ha1.
Qed.

Section Sound.
Variable segs : list Segment.

Lemma mstepF_of : forall RNG E base rom ss ms ms' i w,
  st_ok segs E base rom ss ms ->
  fetch_word segs (zw (ed E (s_pc ss))) = Some w -> is_ecall w = false -> decode_any w = Some (i, 4%Z) ->
  sx_supported i = true -> RiscvSemantics.step segs ms = MachineOk ms' ->
  accs_ok RNG E (sym_accs ss i) -> mstepF segs RNG ms ms'.
Proof.
  intros RNG E base rom ss ms ms' i w (regs & -> & Hregs & _) Hf He Hd Hs Hst Ha.
  split; [reflexivity|]. exists (conc_accs regs i).
  split; [exact (step_accs segs regs _ _ rom w i ms' Hf He Hd Hs Hst) | exact (accs_match RNG E ss regs i Hregs Ha)].
Qed.

Theorem run_soundF : forall C fuel first dirs rds ss acc ss' scs E base rom ms RNG,
  run segs C fuel first dirs rds ss acc = (ss', scs) ->
  scs_denot segs base E scs ->
  funs_ok E (c_fb C) ->
  st_ok segs E base rom ss ms ->
  accs_ok RNG E (run_accs segs C fuel first dirs rds ss) ->
  exists ms', mstepsF segs RNG ms ms' /\ st_ok segs E base rom ss' ms'.
Proof.
  intros C fuel. induction fuel as [|f IH]; intros first dirs rds ss acc ss' scs E base rom ms RNG Hex Hsc Hfb Hst Hac.
  { cbn in Hex. injection Hex as <- <-. exists ms. split; [apply mstepsF_refl|exact Hst]. }
  assert (Hstop : (ss, acc) = (ss', scs) -> exists ms', mstepsF segs RNG ms ms' /\ st_ok segs E base rom ss' ms').
  { intro HX. injection HX as <- <-. exists ms. split; [apply mstepsF_refl|exact Hst]. }
  cbn [run] in Hex. cbn [run_accs] in Hac.
  destruct (s_pc ss) as [pz| | | | | | | | | | | | | | | | | | ] eqn:Hpc; try exact (Hstop Hex).
  destruct (negb first && existsb (Z.eqb pz) (c_stops C)); [exact (Hstop Hex)|].
  destruct (fetch_word segs (Z_to_bv 64 pz)) as [w|] eqn:Hf; [|exact (Hstop Hex)].
  assert (Hf' : fetch_word segs (zw (ed E (s_pc ss))) = Some w) by (rewrite Hpc; exact Hf).
  destruct (is_ecall w) eqn:He; [exact (Hstop Hex)|].
  destruct (decode_any w) as [[i sz]|] eqn:Hd; [|exact (Hstop Hex)].
  destruct (Z.eqb sz 4) eqn:Hsz; cbn [negb] in Hex, Hac; [|exact (Hstop Hex)].
  apply Z.eqb_eq in Hsz. subst sz.
  destruct i;
    try (match type of Hex with
         | context [ step C ?ii ss rds ] =>
             destruct (step C ii ss rds) as [[[ss2 scs2] rds2]|] eqn:Hstep;
               [|exact (Hstop Hex)];
             assert (Hsup : sx_supported ii = true)
               by (first [reflexivity | cbn [step] in Hstep; discriminate Hstep]);
             destruct (accs_ok_app RNG E _ _ Hac) as (Hac1 & Hac2);
             destruct (run_acc segs C f false dirs rds2 ss2 (scs2 ++ acc)) as [pre Hpre];
             rewrite Hex in Hpre; cbn [snd] in Hpre; subst scs;
             assert (Hsc2 : scs_denot segs base E scs2)
               by (apply scs_denot_app in Hsc as [_ Hsc]; apply scs_denot_app in Hsc as [Hsc _]; exact Hsc);
             destruct (step_sound segs C E base rom ss ms ii ss2 scs2 rds rds2 w Hf' He Hd Hstep Hsc2 Hfb Hst)
               as (msA & HstepA & HstA);
             destruct (IH false dirs rds2 ss2 (scs2 ++ acc) ss' _ E base rom msA RNG Hex Hsc Hfb HstA Hac2)
               as (msB & HmsB & HstB);
             exists msB; split; [| exact HstB];
             exact (mstepsF_cons segs RNG ms msA msB
                      (mstepF_of RNG E base rom ss ms msA ii w Hst Hf' He Hd Hsup HstepA Hac1) HmsB)
         end).
  (* a conditional branch: no access *)
  destruct dirs as [|t dirs']; [exact (Hstop Hex)|].
  pose proof Hst as Hst0.
  destruct Hst as (regs & -> & Hregs & Hinv).
  pose proof Hinv as (Hvb & _).
  set (a := sr_get (s_regs ss) rs1) in *. set (b := sr_get (s_regs ss) rs2) in *.
  set (ab' := match c with
              | BC_LT | BC_GE => (mkSx (s_vb ss) (c_fb C) 64 a, mkSx (s_vb ss) (c_fb C) 64 b)
              | _ => (mkZx (s_vb ss) (c_fb C) 64 a, mkZx (s_vb ss) (c_fb C) 64 b)
              end) in *.
  destruct ab' as [a' b'] eqn:Hab.
  set (ss2 := SS (ELit (if t then pz + bv_signed imm else pz + 4)) (s_regs ss) (s_log ss) (s_next ss)
                 (s_vb ss) (s_flat ss) (s_dj ss) (s_sok ss) (s_rd ss)) in *.
  destruct (run_acc segs C f false dirs' rds ss2 (SCBr t c a' b' :: acc)) as [pre Hpre].
  rewrite Hex in Hpre. cbn [snd] in Hpre. subst scs.
  assert (Hbr : sc_denot segs base E (SCBr t c a' b')).
  { apply scs_denot_app in Hsc as [_ Hsc]. exact (Forall_inv Hsc). }
  cbn [sc_denot] in Hbr.
  assert (Htk : branch_taken c (getr regs rs1) (getr regs rs2) = t).
  { rewrite (Hregs rs1), (Hregs rs2). fold a b.
    destruct c; subst ab'; injection Hab as <- <-; unfold br_ok in Hbr;
      rewrite ?(mkZx_ed _ _ E Hvb Hfb), ?(mkSx_ed _ _ E Hvb Hfb) in Hbr;
      cbn [branch_taken]; unfold bv_eqb, bv_ltu, bv_lts; rewrite ?u_zw, ?s_zw;
      destruct t;
      first [ apply Z.eqb_eq; exact Hbr
            | apply Z.eqb_neq; exact Hbr
            | apply Bool.negb_true_iff; apply Z.eqb_neq; exact Hbr
            | apply Bool.negb_false_iff; apply Z.eqb_eq; exact Hbr
            | apply Z.ltb_lt; exact Hbr
            | apply Z.ltb_ge; exact Hbr
            | apply Bool.negb_true_iff; apply Z.ltb_ge; exact Hbr
            | apply Bool.negb_false_iff; apply Z.ltb_lt; exact Hbr ]. }
  assert (HstA : st_ok segs E base rom ss2
                   (mkst regs (if t then btgt (zw (ed E (s_pc ss))) (bv_signed imm)
                               else v_addi (zw (ed E (s_pc ss))) 4)
                         (mem_denot E base (s_log ss)) rom)).
  { exists regs. split; [| split; [exact Hregs | exact Hinv]].
    subst ss2. cbn [s_pc s_log ed]. rewrite Hpc. cbn [ed]. unfold btgt.
    destruct t; rewrite v_addi_zw; reflexivity. }
  destruct (IH false dirs' rds _ _ ss' _ E base rom _ RNG Hex Hsc Hfb HstA Hac) as (msB & HmsB & HstB).
  exists msB. split; [| exact HstB].
  assert (HstepB : RiscvSemantics.step segs (mkst regs (zw (ed E (s_pc ss))) (mem_denot E base (s_log ss)) rom)
                   = MachineOk (mkst regs (if t then btgt (zw (ed E (s_pc ss))) (bv_signed imm)
                                           else v_addi (zw (ed E (s_pc ss))) 4)
                                     (mem_denot E base (s_log ss)) rom)).
  { destruct t.
    - exact (step_branch_tk_gen segs regs _ (mem_denot E base (s_log ss)) rom w c rs1 rs2 imm Hf' He Hd Htk).
    - exact (step_branch_ft_gen segs regs _ (mem_denot E base (s_log ss)) rom w c rs1 rs2 imm Hf' He Hd Htk). }
  refine (mstepsF_cons segs RNG _ _ _ _ HmsB).
  exact (mstepF_of RNG E base rom ss _ _ (Branch c rs1 rs2 imm) w Hst0 Hf' He Hd eq_refl HstepB (Forall_nil _)).
Qed.

Theorem run_exF : forall C fuel first dirs rds ss acc ss' scs E base rom ms RNG,
  run segs C fuel first dirs rds ss acc = (ss', scs) ->
  scs_denot segs base E scs ->
  funs_ok E (c_fb C) ->
  st_ok segs E base rom ss ms ->
  accs_ok RNG E (run_accs segs C fuel first dirs rds ss) ->
  exists R, regs_ok E (s_regs ss') R
         /\ inv_ok segs base E ss'
         /\ mstepsF segs RNG ms (mkst R (zw (ed E (s_pc ss'))) (mem_denot E base (s_log ss')) rom).
Proof.
  intros C fuel first dirs rds ss acc ss' scs E base rom ms RNG Hex Hsc Hfb Hst Hac.
  destruct (run_soundF C fuel first dirs rds ss acc ss' scs E base rom ms RNG Hex Hsc Hfb Hst Hac)
    as (ms' & Hms & (R & Heq & Hregs & Hinv)).
  exists R. split; [exact Hregs|]. split; [exact Hinv|]. rewrite <- Heq. exact Hms.
Qed.
End Sound.

(** ** symex_sound over a footprint: symex_sound's premises, and every access of the run in RNG *)
Theorem symexF_sound :
  forall segs C fuel dirs rds pins vbx decl regs pvals rvals F1 F2 (pc : Z) (pcw : word) mem rom ss' scs
         (RNG : footprint),
  run segs C fuel true dirs rds (entry_state pc pins vbx (length pvals) decl) [] = (ss', scs) ->
  pins_wf pins = true ->
  pcw = zw pc ->
  let E := mkE regs (pvals ++ rvals) F1 F2 in
  scs_denot segs mem E scs ->
  pins_ok E regs pins ->
  vb_goals E vbx ->
  fb_goals E (c_fb C) ->
  rg_goals segs mem E decl ->
  accs_ok RNG E (run_accs segs C fuel true dirs rds (entry_state pc pins vbx (length pvals) decl)) ->
  exists R,
    regs_ok E (s_regs ss') R
    /\ (forall r : reg, reg_in r (changed (sr_pins pins sr_id) (s_regs ss')) = false ->
                       getr R r = getr regs r)
    /\ inv_ok segs mem E ss'
    /\ mstepsF segs RNG (mkst regs pcw mem rom)
              (mkst R (zw (ed E (s_pc ss'))) (mem_denot E mem (s_log ss')) rom).
Proof.
  intros segs C fuel dirs rds pins vbx decl regs pvals rvals F1 F2 pc pcw mem rom ss' scs RNG
    Hrun Hwf Hpc E Hsc Hpins Hvb Hfb Hrg Hac.
  pose proof (entry_st_ok segs regs (pvals ++ rvals) F1 F2 pc pcw pins vbx (length pvals) decl mem rom
                Hwf Hpc Hpins Hvb Hrg) as Hst.
  destruct (run_exF segs C fuel true dirs rds _ [] ss' scs E mem rom
              (mkst regs pcw mem rom) RNG Hrun Hsc (funs_ok_of_goals _ _ Hfb) Hst Hac)
    as (R & HR & Hinv & Hms).
  exists R. split; [exact HR|]. split.
  - apply (regs_ok_frame E _ _ regs R); [|exact HR].
    apply regs_ok_pins; [exact Hwf | apply regs_ok_mkE | exact Hpins].
  - split; [exact Hinv | exact Hms].
Qed.
End FXG.

(** ** The tactic: symex with a footprint RNG. The access goals (one acc_in per load and store) are closed from the
    rng facts in the context: first symexF_acc_hook0 (a fast path for address forms the caller knows; redefine it with
    ::=); for a shadow byte `zw (X / 2 ^ 3 + c)`, an rng over `P / 2 ^ 3 + c` and lia with the divisions as equations;
    otherwise ExecF.rng_acc_litZ / rng_acc_wrapZ and lia; then symexF_acc_hook (redefine it with ::= for addresses
    lia cannot place, e.g. `set` atoms whose bounds are separate facts). Any left over stay as goals. *)
Ltac symexF_acc_hook0 := fail.
Ltac symexF_acc_hook := fail.
Ltac symexF_acc_div :=
  lazymatch goal with
  | |- acc_in ?RNG (_, ?n) =>
      match goal with
      | H : rng RNG (?P / 2 ^ 3 + ?c) ?len |- _ =>
          eapply (rng_acc_litZ RNG (P / 2 ^ 3 + c) len _ n);
            [exact H | reflexivity | lia | Z.div_mod_to_equations; lia]
      end
  end.
Ltac symexF_acc :=
  lazymatch goal with
  | |- acc_in ?RNG (?a, ?n) =>
      first [ symexF_acc_hook0
            | lazymatch a with
              | zw (_ / 2 ^ 3 + _) => first [ symexF_acc_div | symexF_acc_hook ]
              | _ =>
                first [ match goal with
                        | H : rng RNG ?lo ?len |- _ =>
                            eapply (rng_acc_litZ RNG lo len _ n); [exact H | reflexivity | lia | lia]
                        end
                      | match goal with
                        | H : rng RNG ?lo ?len |- _ =>
                            eapply (rng_acc_wrapZ RNG lo len _ n);
                              [exact H | reflexivity | rewrite ?Z.mod_small by lia; lia]
                        end
                      | symexF_acc_hook ]
              end ]
  end.

Ltac symexF segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 RNG ms R HR Hfr Hms :=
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
      [ unfold scs_denot;
        repeat first [ apply Forall_nil | apply Forall_cons ];
        symex_cbn; symex_auto
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ cbn [pins_ok];
          repeat match goal with
                 | |- context [reg_of_nat (Z.to_nat ?z)] =>
                     let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
                     change (reg_of_nat (Z.to_nat z)) with n
                 end;
          symex_cbn;
          repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto
        | assert (Hvb : vb_goals EE vbx);
          [ cbn [vb_goals]; symex_cbn;
            repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto
          | let fbv := eval vm_compute in (c_fb C) in
            assert (Hfb : fb_goals EE fbv);
            [ cbn [fb_goals]; symex_cbn;
              repeat match goal with |- _ /\ _ => split end; try exact I;
              try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto
            | assert (Hsok : rg_goals segs mem EE sok);
              [ cbn [rg_goals];
                repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
                unfold rg_goal; cbn [fst snd]; symex_cbn;
                repeat match goal with
                       | |- context [Z.to_nat ?e] =>
                           let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
                       end;
                try (split; [lia|]); try (split; [lia|]); symex_auto
              | assert (Hacc : accs_ok RNG EE accs);
                [ unfold accs_ok;
                  repeat first [ apply Forall_nil | apply Forall_cons ];
                  cbv beta iota; symex_cbn; try symexF_acc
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
