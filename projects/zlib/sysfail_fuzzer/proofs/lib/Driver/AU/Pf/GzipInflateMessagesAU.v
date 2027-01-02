(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import Tac Image.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Mem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import RunConst.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.LibA Require ExecF.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require GzCallP GzOpenS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require AddrAUS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import DAUSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require Import ShadowA LayoutA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU Require GzCallAU GzOpenSAU RoLitSAU.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzLitFactsAU.
Import ListNotations.
Open Scope Z_scope.

#[local] Abbreviation mem := (word -> option byte).



From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require ZApiMisc.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.J6A Require MsgA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A Require GlobShzA.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.Pf Require GzErrLitPfAU GzLitFactsAU GzErrMsgRo2A.
Definition rows: list (Z*list Z) :=
  RoLitSAU.gz_ro_lits ++ flat_map (fun n=>map (fun p=>(p,ZApiMisc.zmsg n)) (MsgA.msgA_addrs n)) (map Z.of_nat (seq 10 18)).
Lemma row id p : 10<=id<=27 -> In p (MsgA.msgA_addrs id) -> In (p,ZApiMisc.zmsg id) rows.
Proof.
  intros range inside. apply in_or_app;right. apply in_flat_map;exists id;split.
  - replace id with (Z.of_nat (Z.to_nat id)) by lia. apply in_map,in_seq;lia.
  - apply in_map_iff;exists p;auto.
Qed.
Lemma literal p s : In (p,s) RoLitSAU.gz_ro_lits -> In (p,s) rows.
Proof. intro listed;apply in_or_app;now left. Qed.
Definition checked (pair:Z*list Z):bool :=
  let '(p,s):=pair in let n:=Z.of_nat (length s)+1 in
  RoLitSAU.ro_lit_b p s && GzLitFactsAU.lit_fact_b pair &&
  existsb (fun b=>(fst b=?p)&&(snd b=?n)) GlobShzA.ASAN_GLOBALS_A &&
  (p <? AddrAUS.d_switch__table__dsl_op_name) && (p+n+7 <=? AddrAUS.seg1_lo).
Lemma rows_checked : forallb checked rows = true.
Proof. vm_compute;reflexivity. Qed.
Lemma properties p s : In (p,s) rows ->
  RoLitSAU.ro_lit_b p s=true /\ GzLitFactsAU.lit_fact_b (p,s)=true /\
  In (p,Z.of_nat (length s)+1) GlobShzA.ASAN_GLOBALS_A /\
  ~GlobShzA.relro_globA p /\ p+Z.of_nat (length s)+8<=AddrAUS.seg1_lo.
Proof.
  intro listed. pose proof rows_checked as table. rewrite forallb_forall in table.
  specialize (table _ listed). unfold checked in table;rewrite !andb_true_iff in table.
  destruct table as ((((rom & geo) & member) & below) & bound).
  apply existsb_exists in member as ([a n] & present & matches);apply andb_prop in matches as [pos len].
  cbn [fst snd] in pos,len;apply Z.eqb_eq in pos,len;subst a n.
  apply Z.ltb_lt in below;apply Z.leb_le in bound.
  split;[exact rom|]. split;[exact geo|]. split;[exact present|]. unfold GlobShzA.relro_globA;lia.
Qed.
Lemma bytes p s : In (p,s) rows -> RoLitSAU.ro_lit p s.
Proof. intro listed;apply RoLitSAU.ro_lit_of_b;exact (proj1 (properties p s listed)). Qed.
Lemma shadow m p s : GlobShzA.glob_shz_tabA m -> In (p,s) rows -> shz psegsAUS m p (Z.of_nat (length s)+1).
Proof.
  intros (globals & _) listed. destruct (properties p s listed) as (_ & _ & entry & ordinary & _).
  rewrite Forall_forall in globals;destruct (globals _ entry);[contradiction|assumption].
Qed.

Lemma bounds p s : In (p,s) rows -> AddrAUS.img_lo<=p /\ 0<p<=SHB.
Proof.
  intro listed.
  assert (all:forallb (fun r:Z*list Z=>(AddrAUS.img_lo<=?fst r)&&(0<?fst r)&&(fst r<=?SHB)) rows=true)
    by (vm_compute;reflexivity).
  rewrite forallb_forall in all;specialize (all _ listed);cbn [fst] in all.
  rewrite !andb_true_iff,Z.ltb_lt,!Z.leb_le in all;lia.
Qed.
Lemma window m p s : GlobShzA.glob_shz_tabA m -> In (p,s) rows ->
  GzErrMsgRo2A.gem_msg_roA p s /\ OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.AU.D6A.Callee6a.asan_win m p (Z.of_nat (length s)+1).
Proof.
  intros globals listed. destruct (properties p s listed) as (_ & _ & _ & _ & below).
  apply (GzErrMsgRo2A.gem_row_msgA m p (Z.of_nat (length s)+1) s globals (proj1 (bounds _ _ listed)));lia.
Qed.
Lemma facts : forall (a : Z) (s : list Z) (m : word -> option byte),
  In (a, s) rows -> Mem.mem_inv psegsAUS m ->
  Mem.bytes_at psegsAUS m a (map (Z_to_bv 8) (s ++ [0]))
  /\ Forall (fun c => 0 < c < 256) s
  /\ 0 < a /\ Z.of_nat (length s) <= 40
  /\ (exists slack : list byte,
        length slack = 7%nat /\ Mem.bytes_at psegsAUS m (a + Z.of_nat (length s) + 1) slack)
  /\ (forall x, a <= x < a + Z.of_nat (length s) + 8 -> Mem.ro_addr psegsAUS (Z_to_bv 64 x) = true)
  /\ AddrAUS.img_lo <= a /\ a + Z.of_nat (length s) + 8 <= AddrAUS.img_hi
  /\ amem_rng a (Z.of_nat (length s) + 8).
Proof.
  intros a s m Hin MI.
  destruct (bytes a s Hin) as (RO & BY & FA).
  pose proof (properties a s Hin) as (_ & HA & _).
  unfold GzLitFactsAU.lit_fact_b in HA. cbn [fst snd] in HA.
  destruct (image_bytes psegsAUS (a + Z.of_nat (length s) + 1) 7) as [sl|] eqn:IB; [| discriminate HA].
  pose proof (image_bytes_length psegsAUS 7 _ _ IB) as LS.
  apply andb_prop in HA as [HA H6]. apply andb_prop in HA as [HA H5]. apply andb_prop in HA as [HA H4].
  apply andb_prop in HA as [HA H3]. apply andb_prop in HA as [RB H2].
  apply Z.ltb_lt in H2. apply Z.leb_le in H3. apply Z.leb_le in H4. apply Z.leb_le in H5. apply Z.leb_le in H6.
  assert (SHB64 : SHB <= 2 ^ 64) by (apply Z.leb_le; vm_compute; reflexivity).
  split; [exact (BY m MI) |]. split; [exact FA |]. split; [exact H2 |]. split; [exact H3 |].
  split.
  - exists sl. split; [exact LS |].
    apply Mem.ro_bytes_at; [exact MI | lia | rewrite LS; lia | apply ro_bytes_b_sound; exact RB].
  - split; [exact RO |]. split; [exact H4 |]. split; [exact H5 |].
    left. lia.
Qed.

Section GzErrLitA.

  Variable sched_fp : Z -> Prop.
  Variable errno_addrA : word -> Z.
  Variable sys_fpA : Z -> Prop.
  Variable glob_shzS : mem -> Prop.
  Variable str_out : Z -> Z -> Prop.

   
  Hypothesis K_SOR : GzErrLitPfAU.GZ_STR_OUT_RO_A str_out.
   
  Hypothesis K_LITSH : forall (m : mem) (a : Z) (s : list Z),
      glob_shzS m -> In (a, s) rows -> shz psegsAUS m a (Z.of_nat (length s) + 1).

  Lemma branch :
    forall (RNG : ExecF.footprint) (m : mem) aclientS LBs (sp tp : word) (a : Z) (s : list Z) Lm (p : Z) g,
      In (a, s) rows ->
      Mem.mem_inv psegsAUS m -> glob_shzS m ->
      ExecF.rng RNG AddrAUS.img_lo (AddrAUS.img_hi - AddrAUS.img_lo) ->
      ExecF.rng RNG (shadow_of AddrAUS.img_lo) (shadow_of AddrAUS.img_hi - shadow_of AddrAUS.img_lo) ->
      (forall x, GzOpenSAU.gz_error_xA Lm p g x -> AddrAUS.img_hi <= x) ->
      GzCallP.cstr_at psegsAUS str_out m a s /\ 0 < a /\ Z.of_nat (length s) <= 40
      /\ exists slack : list byte,
           GzOpenS.msg_slack psegsAUS m a s slack
           /\ GzCallAU.gz_str_kept_roA psegsAUS sched_fp errno_addrA sys_fpA aclientS LBs sp tp a
                (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
           /\ GzOpenSAU.str_shA RNG m a (Z.of_nat (length s) + 1) (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
           /\ GzOpenSAU.msg_avoids_xA Lm p g a (Z.of_nat (length s) + 1 + Z.of_nat (length slack))
           /\ a + Z.of_nat (length s) + 1 + Z.of_nat (length slack) <= 2 ^ 47.
  Proof.
    intros RNG m aclientS LBs sp tp a s Lm p g Hin MI GS RI RS HX.
    destruct (facts a s m Hin MI)
      as (BY & FA & HA & HL & (slack & LS & BS) & RO & ILO & IHI & AM).
    assert (HI47 : AddrAUS.img_hi <= 2 ^ 47) by (apply Z.leb_le; vm_compute; reflexivity).
    assert (HLO0 : 0 <= AddrAUS.img_lo) by (apply Z.leb_le; vm_compute; reflexivity).
    set (n := Z.of_nat (length s)) in *.
    assert (Hn : 0 <= n) by (unfold n; lia).
    split.
    { unfold GzCallP.cstr_at. fold n. split; [exact BY |]. split; [exact FA |].
      apply K_SOR; [lia |]. intros x Hx. apply RO. lia. }
    split; [exact HA |]. split; [exact HL |].
    exists slack. rewrite LS. change (Z.of_nat 7) with 7.
    split.
    { unfold GzOpenS.msg_slack. fold n. split; [exact BS |]. rewrite LS. change (Z.of_nat 7) with 7.
      pose proof (Z.mod_pos_bound (- (a + n + 1)) 8 ltac:(lia)). lia. }
    split.
    { intros x Hx. right. apply RO. lia. }
    split.
    { unfold GzOpenSAU.str_shA. split; [exact (K_LITSH m a s GS Hin) |].
      split; [replace (n + 1 + 7) with (n + 8) by lia; exact AM |].
      split.
      - eapply ExecF.rng_sub; [exact RI | lia | lia].
      - unfold nshz, shadow_of in *. rewrite !Z.shiftr_div_pow2 in * by lia. change (2 ^ 3) with 8 in *.
        assert (D1 : AddrAUS.img_lo / 8 <= a / 8) by (apply Z.div_le_mono; lia).
        assert (D2 : a / 8 <= (a + (n + 1) - 1) / 8) by (apply Z.div_le_mono; lia).
        assert (D3 : (a + (n + 1) - 1) / 8 + 1 <= AddrAUS.img_hi / 8).
        { replace ((a + (n + 1) - 1) / 8 + 1) with ((a + (n + 1) - 1 + 1 * 8) / 8)
            by (rewrite Z.div_add by lia; reflexivity).
          apply Z.div_le_mono; lia. }
        rewrite Z2Nat.id by lia.
        eapply ExecF.rng_sub; [exact RS | lia | lia]. }
    split.
    { intros x Hx HXx. specialize (HX x HXx). lia. }
    lia.
  Qed.
End GzErrLitA.
