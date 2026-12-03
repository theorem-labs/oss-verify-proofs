(*                     (                    ): r2 port of         D17b/D6A/TfA_19.v by           's relabel_a1 + repath_a1 (base md5         ); hand rows,      speed edition, proof structure only (About of every declaration compared with the published plain edition): a text-local lia that tries the unguarded relevance prune first (                    ); the run Ltacs engine-only, their side closer its own sentence after each run, its alternatives tried hits first (TfA_4's profile; the 11-15 list kept after them;                 ); statements and proofs otherwise as 11-15. *)
(*         (ASan trees.c,          ): _tr_flush_block on the dsl ASan image, part 19: the dynamic arm's first two sends
   (D6U/TFB6u_6's stage1 / stage2 in the FI form, each a keep or a flush of the inlined send_bits with every access
   behind its shadow check): send_bits(DYN_TREES << 1 + last, 3) (+0xd24 -> +0xe8c) and, after l_desc.max_code /
   d_desc.max_code are read, send_bits(lcodes - 257, 5) (+0xe8c -> +0xfc4). NEW. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout FillWinMem TreeMem BitsModel BitsModel2 MemFill RomRead TreesRod BitsLib BuildTreeLib.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees LmatchModel FillWinModel TreeModel SendModel TreesTab BuildTreeModel GenBitlenModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase AFake_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA LayoutA StackA ShadowWrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a ShadowE1 ShadowSym RtCellsA TreesApi6a TrApi6a TreesRod6a TreesRodA6a DeflKitA6a TreesApiF6a FrameA TfA_1 TfA_3 TfA_1w TfA_4 TfA_16 TfA_17 TrAlign6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import BtTac6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require BtA_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require TFB6u_1 TFB6u_3 CompressBlk6u_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import LiaTuning.
Local Ltac prune_rel_ug := ltac2:(Ltac2.Control.enter (fun _ =>
  Ltac2.Std.clear (OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.LiaTuning.rv4_ids Ltac2.Init.false (Ltac2.Control.hyps ())))).
Local Ltac rlia := prune_rel_ug; zify_noeuclid_nosat; Z.euclidean_division_equations_cleanup; xlia zchecker.
Local Ltac lia ::= first [ rlia | (Zify.zify; xlia zchecker) ].
Import ListNotations.
Local Open Scope Z_scope.
Local Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.

(* a shadow byte by sh_rd, a tree entry through the function environment, else BtTac6a's (cells / cell) *)
Ltac tf_read_hook :=
  first [ sh_rd
        | lazymatch goal with
          | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
              lazymatch v with
              | pb ?tt ?i =>
                  match goal with H : cells sg m ?P 4 2%nat ?len (arr_get tt) |- _ =>
                    eapply (CompressBlk6u_1.pb_read4m sg m P len tt i a H); [lia | lia] end
              | arr_get bl_order_a ?i =>
                  match goal with H : cells sg m ?P 1 1%nat _ (arr_get bl_order_a) |- _ =>
                    eapply (bytes_read_at sg m P _ (arr_get bl_order_a) i a _ H);
                      [lia | pose proof (bl_order_bound i); lia | lia | reflexivity] end
              end
          end
        | bt_read_hook ].
Local Ltac symex_read_hook ::= tf_read_hook.

Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.

Section Walk.
Variables (F : franges) (mem0 mem : word -> option byte).
Variables (S : Z) (p : ds_ptrs) (PBL : Z) (ds : deflate_state) (ra : word) (sp : Z).
Variables (buf : option Z) (bufp len last : Z).
Variables (RNG : footprint) (L : ABase.alayout) (LB : list ABase.ablock).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation SP := (sp - 112).
Local Abbreviation TM := (p_strm p + 88).

Hypothesis HH : TFHa F mem0 mem S p PBL ds ra sp buf bufp len last RNG L LB.
Local Abbreviation FI := (TfA_1.FI F mem0 mem S p PBL sp L LB).
Local Abbreviation KR := (TfA_3.KR S sp bufp len last).

Let HLb : BRH F S p PBL := tfa_L HH.
Let Hcf : call_frame F mem S PB PBL sp TFB_FRAME6a := tfa_fr HH.

Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw ?A, _) =>
      lazymatch A with
      | context [_ / 2 ^ 3] =>
          match goal with H : rng RNG _ _ |- _ =>
            eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | Z.div_mod_to_equations; lia] end
      | _ => match goal with H : rng RNG _ _ |- _ => acc_by H end
      end
  end.

Local Ltac side_closer :=
  try solve [ intros; cbn [TFB6u_1.tfF]; first [apply pb_range | apply bl_order_bound]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | cbn [TFB6u_1.tfF]; symex_read_auto
            | cbn [TFB6u_1.tfF]; bt_vfix; first [assumption | lia]
            | assumption
            | rewrite ?szwrap_small by lia; lia
            | change (2 ^ 3) with 8 in *; zcond_close
            | sh_rd
            | sh_sep
            | symmetry; apply zw_u
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ => rewrite H; first [ f_equal; lia | reflexivity ] end
            | symexF_acc ].

(* EVar 32 S, 33 last, 34 stored_len, 35 buf, 36 SP, 37 strm, 38 data_type mod 2 ^ 32 *)
Definition dVB : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 32); (39%nat, 2 ^ 64)].
Definition KPA : list (Z * expr) :=
  [(9, EVar 32); (18, EVar 33); (20, EVar 34); (21, EVar 35); (23, ELit 2147450880);
   (8, EAdd (EVar 32) (ELit 5912)); (24, EAdd (EVar 32) (ELit 2047)); (19, EAdd (EVar 32) (ELit 2506));
   (2, EVar 36)].

Local Ltac run C fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac run_post :=
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- context [mstepsF _ _ _ _] => idtac
  | |- _ => side_closer
  end.
(* open an FI memory: the state's cells and bounds, its zero shadow, the footprint's ranges *)
Local Ltac open_fi HF :=
  let HB := fresh "HB" in let HRC := fresh "HRC" in let MF := fresh "MF" in
  pose proof HF as HF'; destruct HF' as (HB & HRC & _ & MF & _); unfold mapped, TFB_FRAME6a, BT_FRAME6a in MF;
  let HS' := fresh "HS'" in let HPB' := fresh "HPB'" in let HD := fresh "HD" in
  pose proof HLb as HL'; destruct HL' as (HS' & HPB' & HD & _); unfold dsl_SIZE in HS', HD;
  let MS := fresh "MS" in let MP := fresh "MP" in let Hsc := fresh "Hsc" in let Har := fresh "Har" in
  destruct (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & _ & _ & MS & MP & _); unfold mapped, dsl_SIZE in MS, MP;
  let TLc := fresh "TLc" in let TLd := fresh "TLd" in let TDd := fresh "TDd" in let BLc := fresh "BLc" in
  let BLd := fresh "BLd" in
  pose proof (arrays_fc s6a_segs _ _ _ TL Har) as TLc; pose proof (arrays_dl s6a_segs _ _ _ TL Har) as TLd;
  pose proof (arrays_dl s6a_segs _ _ _ TD Har) as TDd;
  pose proof (arrays_fc s6a_segs _ _ _ TB Har) as BLc; pose proof (arrays_dl s6a_segs _ _ _ TB Har) as BLd;
  cbn [toff tsize tree_fc tree_dl] in TLc, TLd, TDd, BLc, BLd;
  replace (S + 212 + 2) with (S + 214) in TLd by lia; replace (S + 2504 + 2) with (S + 2506) in TDd by lia;
  replace (S + 2748 + 2) with (S + 2750) in BLd by lia;
  let HSZ := fresh "HSZ" in
  pose proof (TfA_1.fi_shzS _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF) as HSZ; unfold dsl_SIZE in HSZ;
  let HS8 := fresh "HS8" in pose proof (ubt_S8 _ _ (tfa_ub HH)) as HS8;
  let HAS := fresh "HAS" in let HASu := fresh "HASu" in
  pose proof (tfa_amS HH) as HAS; unfold dsl_SIZE in HAS; pose proof HAS as HASu; unfold amem_rng, SHB, HIGHMEM_LO in HASu;
  let HAS' := fresh "HAS'" in pose proof HAS as HAS';
  let HAF := fresh "HAF" in pose proof (tfa_amF HH) as HAF; unfold TFB_FRAME6a, BT_FRAME6a in HAF;
  let SH := fresh "SH" in pose proof (tf_sp_hi _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH) as SH;
  unfold TFB_FRAME6a, BT_FRAME6a, HIGHMEM_LO in SH;
  let HRS := fresh "HRS" in pose proof (tfa_rS HH) as HRS; unfold dsl_SIZE in HRS;
  let HRSd := fresh "HRSd" in
  assert (HRSd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1))
    by (apply BtA_1.bt_shz_rng_div; [lia | lia | exact (tfa_rSs HH)]);
  let HRI := fresh "HRI" in pose proof (tfa_rI HH) as HRI.


Local Abbreviation FIW := (TfA_1w.FIW F mem0 mem S p PBL sp L LB).

(* the dynamic arm's registers: S, last, the shadow base, &opt_len, S + 2047, the frame, &bi_valid, its shadow byte's
   address, max_blindex, 0xffff *)
Definition DK (R : bvmap 5 word) (mb : Z) : Prop :=
  getr R 9 = zw S /\ getr R 18 = zw last /\ getr R 23 = zw 2147450880 /\ getr R 8 = zw (S + 5912)
  /\ getr R 24 = zw (S + 2047) /\ getr R 2 = zw SP /\ getr R 22 = zw (S + 5940)
  /\ getr R 16 = zw ((S + 5940) / 2 ^ 3 + 2147450880) /\ getr R 15 = zw mb /\ getr R 5 = zw 65535.
Definition DKP : list (Z * expr) :=
  [(9, EVar 32); (18, EVar 33); (23, ELit 2147450880); (8, EAdd (EVar 32) (ELit 5912));
   (24, EAdd (EVar 32) (ELit 2047)); (2, EVar 36); (22, EAdd (EVar 32) (ELit 5940));
   (16, EAdd (EShr (EAdd (EVar 32) (ELit 5940)) 3) (ELit 2147450880)); (15, EVar 41); (5, ELit 65535)].
(* after the first send: DK, S + 2506, the new bi_valid *)
Definition DR1 (R : bvmap 5 word) (mb : Z) (X : deflate_state) : Prop :=
  DK R mb /\ getr R 19 = zw (S + 2506) /\ getr R 11 = zw (ds_bi_valid X).
(* after the second: DK, d_max_code, l_max_code, the new bi_valid *)
Definition DR2 (R : bvmap 5 word) (mb lm dm : Z) (X : deflate_state) : Prop :=
  DK R mb /\ getr R 19 = zw dm /\ getr R 12 = zw lm /\ getr R 11 = zw (ds_bi_valid X).

Definition dC : cfg := CFG TFB6u_1.FBv [] [EVar 1%nat]
  [(addr! (AddrA.f__tr_flush_block + 0xe8c)); (addr! (AddrA.f__tr_flush_block + 0xfc4))] [].
(* EVar 32 S, 33 last, 34 stored_len, 35 buf, 36 SP, 37 PB, 38 pending, 39 bi_buf, 40 bi_valid, 41 mb,
   42 l_max_code, 43 d_max_code *)
Definition dVB2 : bounds :=
  [(32%nat, 2 ^ 63); (33%nat, 2); (34%nat, 2 ^ 32); (35%nat, 2 ^ 64); (36%nat, 2 ^ 63); (37%nat, 2 ^ 63);
   (38%nat, 2 ^ 63); (39%nat, 65536); (40%nat, 17); (41%nat, 19); (42%nat, 573); (43%nat, 61)].

Local Ltac rund fuel dirs rds pins pv X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vbv := eval vm_compute in dVB2 in
  let rdv := eval vm_compute in rds in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dC fuel dirs rdv pinsv vbv NoRegions pv NoVals (TFB6u_1.tfF X) F0' RNG
           (mkst regs pc m s6a_rom) R HR Hfr Hms
  end.
Local Ltac br_fwdW HB M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) (Z_to_le_bytes ?w ?v) =>
      br_fwdW HB M1;
      lazymatch goal with
      | H1 : BR ?sg ?AL ?AD ?AB ?F ?mem0 ?S ?p ?PBL M1 ?s1, HL : BRH ?F ?S ?p ?PBL |- _ =>
          let H2 := fresh "HBR" in
          lazymatch a with
          | S + 40 => pose proof (BR_st_pending sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5936 => pose proof (BR_st_bi_buf sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | S + 5940 => pose proof (BR_st_bi_valid sg AL AD AB F mem0 S p PBL HL M1 s1 v H1) as H2
          | _ =>
              let Hi := fresh in
              let ty := constr:(0 <= a - p_pending_buf p < PBL) in
              assert (Hi : ty) by lia;
              pose proof (BR_st_pb sg AL AD AB F mem0 S p PBL HL M1 s1 a (a - p_pending_buf p) v H1 ltac:(lia) Hi) as H2;
              clear Hi
          end;
          clear H1
      end
  | _ => let H := fresh "HBR" in pose proof HB as H
  end.

Local Ltac rod_t2 HRC MS MP :=
  apply (trees_rod_clearA_wr _ _ HRC);
  repeat (apply wr_ok_wbytes;
          [ | let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx;
              rewrite ?length_Z_to_le_bytes in Hx; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length] in Hx;
              first [apply MS; lia | apply MP; lia]
            | lia | rewrite ?length_Z_to_le_bytes; cbn; lia ]);
  apply wr_ok_refl.
Local Ltac ag_t2 :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; unfold TfA_1w.G2; cbn [app];
              first [ apply sub_franges_here; unfold dsl_SIZE; cbn; lia
                    | apply sub_franges_later; apply sub_franges_here; cbn; lia ] ]);
  apply agree_out_refl.
Local Ltac gr_t := let x := fresh "x" in let Hx := fresh "Hx" in intros x Hx; repeat apply wbytes_grows; exact Hx.

(* the run's end: FI over the forwarded state (its equation left as the one goal), the registers, the frame *)
Local Ltac d_fin HF0 HB HRC MS MP :=
  lazymatch goal with
  | HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
      br_fwdW HB M;
      lazymatch goal with
      | H1 : BR _ _ _ _ _ _ _ _ _ M ?s1 |- _ =>
          exists R, M; split; [exact Hms|];
          split; [ apply (TfA_1w.fiw_step F mem0 mem S p PBL sp L LB _ _ _ _ _ HF0);
                   [ eapply BR_eqst; [exact H1|] | rod_t2 HRC MS MP | ag_t2 | gr_t ]
                 | split; [try unfold DK; try unfold TfA_3.KR; bt_regs_of HR Hfr | bt_fr_weak Hfr] ]
      end
  end.

(* the send's equations: the new bi_buf (BitsModel2.nb_eqm2), its two bytes, the flushed carry, bi_valid *)
Local Ltac modeq :=
  lazymatch goal with
  | |- ?A mod 2 ^ 16 = ?B mod 2 ^ 16 =>
      first [ reflexivity | f_equal; lia | rewrite <- (Z.mod_add B 1 (2 ^ 16)) by lia; f_equal; lia ]
  end.
Local Ltac nbt := unfold sb_nb; apply nb_eqm2; [lia | rewrite szwrap_eqm by lia; apply Z.mod_small; lia | modeq].

Lemma carry_gen : forall ve v k b, 0 <= ve < 2 ^ 16 -> ve = v mod 2 ^ 16 -> k = Buf_size - b -> 0 <= k < 32 ->
  zaluw ALU_SRL ve k mod 2 ^ 16 = Z.shiftr (wrap16 v) (Buf_size - b).
Proof.
  intros ve v k b Hve E Ek Hk. rewrite <- Ek. rewrite zaluw_srl_small by lia. rewrite wrap16_mod', <- E.
  rewrite Z.shiftr_div_pow2 by lia. apply Z.mod_small.
  assert (1 <= 2 ^ k) by (change 1 with (2 ^ 0); apply Z.pow_le_mono_r; lia).
  split; [apply Z.div_pos; lia|]. apply Z.div_lt_upper_bound; nia.
Qed.

Local Ltac carry_t :=
  rewrite ?szwrap32_small by lia; apply carry_gen;
  [ first [ lia | apply Z.mod_pos_bound; lia
          | change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; apply Z.mod_pos_bound; lia ]
  | first [ rewrite Z.mod_small by lia; lia | modeq
          | change 65535 with (Z.ones 16); rewrite Z.land_ones by lia; modeq ]
  | unfold Buf_size; lia
  | lia ].

Local Ltac seq_close :=
  first [ reflexivity
        | lia
        | nbt
        | apply TfA_17.as2; [lia | lia | apply byte0_eq; nbt | apply TrAlign6a.byte1_eqA; nbt]
        | carry_t
        | rewrite ?szwrap32_small by lia; unfold Buf_size; lia ].

Local Ltac open_bits HF0 Hsc :=
  let C40 := fresh "C40" in let C16 := fresh "C16" in let C5936 := fresh "C5936" in let C5940 := fresh "C5940" in
  pose proof (dsl_pending _ _ _ _ _ _ _ _ Hsc) as C40; pose proof (dsl_pending_buf _ _ _ _ _ _ _ _ Hsc) as C16;
  pose proof (dsl_bi_buf _ _ _ _ _ _ _ _ Hsc) as C5936; pose proof (dsl_bi_valid _ _ _ _ _ _ _ _ Hsc) as C5940;
  let HSZP := fresh "HSZP" in pose proof (TfA_1.fi_shzP _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ HH _ _ _ HF0) as HSZP;
  let HAP := fresh "HAP" in let HAPu := fresh "HAPu" in
  pose proof (tfa_amP HH) as HAP; pose proof HAP as HAPu; unfold amem_rng, SHB, HIGHMEM_LO in HAPu;
  let HRP := fresh "HRP" in let HPBL := fresh "HPBL" in pose proof (tfa_rP HH) as HRP; pose proof (tfa_pbl HH) as HPBL;
  let HRPd := fresh "HRPd" in
  assert (HRPd : rng RNG (p_pending_buf p / 2 ^ 3 + 2147450880)
                   ((p_pending_buf p + PBL - 1) / 2 ^ 3 - p_pending_buf p / 2 ^ 3 + 1))
    by (apply BtA_1.bt_shz_rng_div; [lia | lia | exact (tfa_rPs HH)]).

(* +0xd24: send_bits(DYN_TREES << 1 + last, 3) *)
Lemma d1A : forall regs m1 m X mb,
  FI m1 m X -> KR regs -> getr regs 22 = zw (S + 5940) -> getr regs 13 = zw (ds_bi_valid X) ->
  getr regs 16 = zw ((S + 5940) / 2 ^ 3 + 2147450880) -> getr regs 15 = zw mb -> 0 <= mb <= 18 ->
  0 <= bufp < 2 ^ 64 -> BINV PBL X -> sb_room PBL X 3 ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xd24)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0xe8c)) : word) m' s6a_rom)
    /\ FIW m1 m m' (send_bits X (Z.shiftl DYN_TREES 1 + last) 3) /\ DR1 R mb (send_bits X (Z.shiftl DYN_TREES 1 + last) 3)
    /\ (forall r : reg, reg_in r [5; 6; 7; 10; 11; 12; 13; 14; 17; 28; 29]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mb HF HK P22 P13 P16 P15 Hmb Hbufp HBI Hroom. pose proof HF as HF0. open_fi HF.
  destruct HK as (K8 & K9 & K20 & K21 & K23 & K18 & K24 & K19 & K2).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof HBI as (Hbv & Hbb & Hpend). open_bits HF0 Hsc. unfold DR1, sb_room in *.
  replace (Z.shiftl DYN_TREES 1 + last) with (last + 4) by (change (Z.shiftl DYN_TREES 1) with 4; lia).
  pose proof (sb_nb_range X (last + 4)) as Hnb.
  destruct (Z.le_gt_cases (ds_bi_valid X) 13) as [A1|A1].
  - assert (Ebv : ds_bi_valid (send_bits X (last + 4) 3) = ds_bi_valid X + 3)
      by (rewrite send_bits_keep_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_keep_eq by (unfold Buf_size; lia).
    rund 60%nat [true; false; false] [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0)]
      (TfA_4.KPA ++ [(22, EAdd (EVar 32) (ELit 5940)); (13, EVar 40);
                     (16, EAdd (EShr (EAdd (EVar 32) (ELit 5940)) 3) (ELit 2147450880)); (15, EVar 41)])
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb] X.
    all: run_post.
    d_fin HF0 HB HRC MS MP. st_eq; seq_close.
  - specialize (Hroom ltac:(unfold Buf_size; lia)).
    assert (Ebv : ds_bi_valid (send_bits X (last + 4) 3) = ds_bi_valid X + 3 - 16)
      by (rewrite send_bits_flush_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_flush_eq by (unfold Buf_size; lia).
    rund 120%nat [false; false; false; false; false; false; false; false]
      [RVal (ELit 0); RVal (EVar 39); RVal (ELit 0); RVal (ELit 0); RVal (EVar 38); RVal (EVar 37); RVal (ELit 0);
       RVal (ELit 0); RVal (ELit 0); RVal (EVar 40)]
      (TfA_4.KPA ++ [(22, EAdd (EVar 32) (ELit 5940)); (13, EVar 40);
                     (16, EAdd (EShr (EAdd (EVar 32) (ELit 5940)) 3) (ELit 2147450880)); (15, EVar 41)])
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb] X.
    all: run_post.
    d_fin HF0 HB HRC MS MP. st_eq; seq_close.
Qed.

(* +0xe8c: l_max_code, d_max_code; send_bits(lcodes - 257, 5) *)
Lemma d2A : forall regs m1 m X mb,
  FI m1 m X -> DR1 regs mb X -> 0 <= mb <= 18 -> 0 <= bufp < 2 ^ 64 -> BINV PBL X -> sb_room PBL X 5 ->
  256 <= ds_l_max_code X < 572 -> 0 <= ds_d_max_code X < 60 ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f__tr_flush_block + 0xe8c)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f__tr_flush_block + 0xfc4)) : word) m' s6a_rom)
    /\ FIW m1 m m' (send_bits X (ds_l_max_code X + 1 - 257) 5)
    /\ DR2 R mb (ds_l_max_code X) (ds_d_max_code X) (send_bits X (ds_l_max_code X + 1 - 257) 5)
    /\ (forall r : reg, reg_in r [6; 7; 10; 11; 12; 13; 14; 19; 28; 29]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X mb HF H1 Hmb Hbufp HBI Hroom Hl Hd. pose proof HF as HF0. open_fi HF.
  destruct H1 as ((K8 & K9 & K23 & K18 & K24 & K2 & K22 & K16 & K15 & K5) & K19 & K11).
  pose proof (tfa_last HH) as Hlast. pose proof (tfa_len HH) as Hlen.
  pose proof HBI as (Hbv & Hbb & Hpend). open_bits HF0 Hsc. unfold DR2, sb_room in *.
  pose proof (dsl_l_desc_max_code _ _ _ _ _ _ _ _ Hsc) as Cml. pose proof (dsl_d_desc_max_code _ _ _ _ _ _ _ _ Hsc) as Cmd.
  pose proof (sb_nb_range X (ds_l_max_code X + 1 - 257)) as Hnb.
  destruct (Z.le_gt_cases (ds_bi_valid X) 11) as [A1|A1].
  - assert (Ebv : ds_bi_valid (send_bits X (ds_l_max_code X + 1 - 257) 5) = ds_bi_valid X + 5)
      by (rewrite send_bits_keep_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_keep_eq by (unfold Buf_size; lia).
    rund 80%nat [false; false; true; false; false]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 42); RVal (EVar 43); RVal (ELit 0); RVal (EVar 39); RVal (ELit 0)]
      (DKP ++ [(19, EAdd (EVar 32) (ELit 2506)); (11, EVar 40)])
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb;
       ds_l_max_code X; ds_d_max_code X] X.
    all: run_post.
    d_fin HF0 HB HRC MS MP. st_eq; seq_close.
  - specialize (Hroom ltac:(unfold Buf_size; lia)).
    assert (Ebv : ds_bi_valid (send_bits X (ds_l_max_code X + 1 - 257) 5) = ds_bi_valid X + 5 - 16)
      by (rewrite send_bits_flush_eq by (unfold Buf_size; lia); reflexivity).
    rewrite Ebv. rewrite send_bits_flush_eq by (unfold Buf_size; lia).
    rund 140%nat [false; false; false; false; false; false; false; false; false; false]
      [RVal (ELit 0); RVal (ELit 0); RVal (EVar 42); RVal (EVar 43); RVal (ELit 0); RVal (EVar 39); RVal (ELit 0);
       RVal (ELit 0); RVal (EVar 38); RVal (EVar 37); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 40)]
      (DKP ++ [(19, EAdd (EVar 32) (ELit 2506)); (11, EVar 40)])
      [S; last; len; bufp; SP; p_pending_buf p; ds_pending X; ds_bi_buf X; ds_bi_valid X; mb;
       ds_l_max_code X; ds_d_max_code X] X.
    all: run_post.
    d_fin HF0 HB HRC MS MP. st_eq; seq_close.
Qed.

End Walk.
End FXG.
