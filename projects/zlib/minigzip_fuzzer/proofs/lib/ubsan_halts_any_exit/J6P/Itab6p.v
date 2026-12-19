(*         2026-10-30 (P callee kits, TL 18:17Z): J6P/Callee6ip's itable_run6p proved on the dsl plain image from the
   plain inflate_table walk I6P/P_It7.itable_s (I6S's, relocated:                 ). The proof is        's converter
   trial of J6S/Itab6 (tablify against                      +                         ), Requires re-pointed by
                               *)
(* [comment removed for export] *)
(* [comment removed for export] *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require AddrP.
(* tablify: table AddrEP.v md5 11db04b691a4262eab0cf7f64c3616fe *)
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run Fs.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit Require Import PropExec CatExec CatSim SeqExec StoreOk Frame Hoare StepTac.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel IKBridge.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.ZlibSpec.zmodel Require Import Prog ZIface InflateState Inftrees ItCovIface InflateInvCov ItableAeq.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK Require Import TSet MstepsGrows ZStep ZMem ZArr ZCall ZCallL IGlue.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.IK6P Require Import IDefs ISpecs.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.I6P Require Import Base P_It1 P_It7.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.DP Require DPImg.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6P Require Import Segs6p Callee6p.
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.D6S Require Import CalleeKits6_free.   (* all_regs, frame_of_keeps *)
From OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.J6P Require Import InflRod6p InflCtx6p Callee6ip.
Import ListNotations.
Local Open Scope Z_scope.
(* [comment removed for export] *)
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.minigzip_fuzzer.lib.ubsan_halts_any_exit.PropExec.FPState}.

(* [comment removed for export] *)
Definition MD0 : Model := mkModel [] (mkVmMaps [] [] (Z_to_bv 64 0) (Z_to_bv 64 0) 0) IEof Fs.fs_empty None None None.
Lemma MD0_halted : m_halted MD0 = None.
Proof. reflexivity. Qed.

(* [comment removed for export] *)
Lemma R_segs_s6p : R_segs = DPImg.psegs.
Proof. reflexivity. Qed.

(* [comment removed for export] *)
Lemma rom_ok_of_rod6p : forall M, rod6p_clear M -> rom_ok M.
Proof.
  intros M H x Hx. unfold ROM_LO, ROM_HI in Hx. unfold rod6p_clear, ROD6P_LO, ROD6P_HI in H. apply H. lia.
Qed.

(* [comment removed for export] *)
Lemma rom_it_tabs6p : forall M, rom_ok M ->
  mem_arr 2 R_segs M LBASE_ADDR 29 (arr_get lbase_a) /\ mem_arr 2 R_segs M LEXT_ADDR 29 (arr_get lext_a) /\
  mem_arr 2 R_segs M DBASE_ADDR 32 (arr_get dbase_a) /\ mem_arr 2 R_segs M DEXT_ADDR 32 (arr_get dext_a).
Proof.
  (* s1 2026-11-12 (p12, lext 203): the READ RANGE: the image's 31-entry tables are claimed for the model at their
     first 29 entries (Base.mem_arr_take, Base.lext_f_model: the model's lext[29] is 203, the 1.4 image's 71) *)
  intros M H. cbv [LBASE_ADDR LEXT_ADDR DBASE_ADDR DEXT_ADDR].
  split; [eapply mem_arr_ext; [eapply mem_arr_take; [apply rom_lbase_arr; exact H | lia]
                              | intros; apply lbase_f_model; lia]|].
  split; [eapply mem_arr_ext; [eapply mem_arr_take; [apply rom_lext_arr; exact H | lia]
                              | intros; apply lext_f_model; assumption]|].
  split; [eapply mem_arr_ext; [apply rom_dbase_arr; exact H | intros; apply dbase_f_model; assumption]|].
  eapply mem_arr_ext; [apply rom_dext_arr; exact H | intros; apply dext_f_model; assumption].
Qed.

(* [comment removed for export] *)
Lemma cells_extf : forall M P st (w : nat) n (f g : Z -> Z),
  cells DPImg.psegs M P st w n f -> (forall i, 0 <= i < n -> f i = g i) -> cells DPImg.psegs M P st w n g.
Proof. intros M P st w n f g H E i Hi. rewrite <- (E i Hi). exact (H i Hi). Qed.

(* [comment removed for export] *)
Lemma it_keeps_cover :
  forallb (fun r : reg => reg_in r it_clob6p || bv_eqb r 0%bv || reg_in r [2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv) all_regs = true.
Proof. vm_compute. reflexivity. Qed.

(* [comment removed for export] *)
Lemma land_of_ret_ok : forall ra : word, ret_ok ra -> Z.land (bv_unsigned ra) (-2) = bv_unsigned ra.
Proof.
  intros ra H. unfold ret_ok, SeqExec.v_jalr, jalr_tgtZ in H. rewrite Z.add_0_r in H.
  apply (f_equal bv_unsigned) in H. rewrite Z_to_bv_unsigned in H.
  pose proof (u64_range ra) as B.
  assert (R0 : 0 <= Z.land (bv_unsigned ra) (-2)) by (apply Z.land_nonneg; lia).
  assert (R : Z.land (bv_unsigned ra) (-2) < 2 ^ 64).
  { apply Z_bounded_by_bits; [lia | exact R0 |].
    intros k Hk. rewrite Z.land_spec, (Z_testbit_high 64 (bv_unsigned ra) k) by lia. reflexivity. }
  rewrite bv_wrap_small in H; [exact H|]. unfold bv_modulus. lia.
Qed.

Theorem itable_run6p_ok : itable_run6p.
Proof.
  unfold itable_run6p. intros M R ty S lo codes nx bits pb usp ra lens tbl work.
  intros G10 G11 G12 G13 G14 G15 G2 G1 RET Hpb HS0 HS1 HS16 HoS Husp0 Husp1 Husp47 Husp16 HSb MF MS ROD Llen Ltbl Lwork
         Clens Ccodes Cwork Cnx Cpb Blens Btbl Bwork Hlo0 Hloc Hc0 Hl15 HtyC HtyD HtyL Hbits Hnx0 Hroom.
  cbv zeta. unfold ITFR6p, IMG6P_TOP in *. unfold offimg, IMG6P_TOP in HoS.
  pose proof (u64_range ra) as Bra.
  (* [comment removed for export] *)
  set (Rb := zlift R).
  assert (Gk : forall rg : reg, bv_eqb rg 0%bv = false -> zget_l Rb [] (bv_key rg) = bv_unsigned (getr R rg)).
  { intros rg Hr. cbv [zget_l alookup]. subst Rb. rewrite zget_zlift, (getr_reg_get R rg Hr). reflexivity. }
  assert (GZ : forall (rg : reg) k v, bv_eqb rg 0%bv = false -> bv_key rg = k -> getr R rg = zw v -> 0 <= v < 2 ^ 64 -> zget_l Rb [] k = v).
  { intros rg k v Hr <- Hv Bv. rewrite (Gk rg Hr), Hv. apply u_zw_small. exact Bv. }
  assert (LA0 : zget_l Rb [] kA0 = cty ty) by (apply (GZ 10%bv); [reflexivity | reflexivity | rewrite G10; destruct ty; reflexivity | destruct ty; cbn; lia]).
  (* s1 (            ) 2026-11-12, zlib 1.4: I6P's base p is S + 16 (the 1.4 state has 16 more bytes of scalars; the
     walk's own offsets p + 152 / 144 / 792 / 1368 / 120 / 124 are lens / next / work / codes / lenbits / distbits) *)
  assert (LA1 : zget_l Rb [] kA1 = S + 16 + o_lens + 2 * lo) by (apply (GZ 11%bv); [reflexivity | reflexivity | unfold o_lens; rewrite G11; f_equal; lia | unfold o_lens; lia]).
  assert (LA2 : zget_l Rb [] kA2 = codes) by (apply (GZ 12%bv); [reflexivity | reflexivity | exact G12 | lia]).
  assert (LA3 : zget_l Rb [] kA3 = S + 16 + o_next) by (apply (GZ 13%bv); [reflexivity | reflexivity | unfold o_next; rewrite G13; f_equal; lia | unfold o_next; lia]).
  assert (LA4 : zget_l Rb [] kA4 = pb) by (apply (GZ 14%bv); [reflexivity | reflexivity | exact G14 | lia]).
  assert (LA5 : zget_l Rb [] kA5 = S + 16 + o_work) by (apply (GZ 15%bv); [reflexivity | reflexivity | unfold o_work; rewrite G15; f_equal; lia | unfold o_work; lia]).
  assert (LSP : zget_l Rb [] kSP = usp) by (apply (GZ 2%bv); [reflexivity | reflexivity | exact G2 | lia]).
  assert (LRA : zget_l Rb [] kRA = bv_unsigned ra) by (change kRA with (bv_key (1%bv : reg)); rewrite (Gk 1%bv eq_refl), G1; reflexivity).
  pose proof (land_of_ret_ok ra RET) as Hret.
  (* [comment removed for export] *)
  pose proof (rom_ok_of_rod6p M ROD) as ROM. pose proof (rom_it_tabs6p M ROM) as (Tlb & Tle & Tdb & Tde). rewrite R_segs_s6p in Tlb, Tle, Tdb, Tde.
  assert (Wf : mem_wr DPImg.psegs M (usp - 192) 192) by (apply mapped_mem_wr; [lia | lia | exact MF]).
  assert (Wp : mem_wr DPImg.psegs M (S + 16) STATE_SIZE) by (unfold STATE_SIZE; apply mapped_mem_wr; [lia | lia | intros x Hx; apply MS; lia]).
  assert (Alens : mem_arr 2 DPImg.psegs M (S + 16 + o_lens) N_LENS (arr_get lens))
    by (unfold o_lens, N_LENS; replace (S + 16 + 152) with (S + 168) by lia; apply cells_mem_arr; [lia | lia | lia | lia | exact Clens]).
  assert (Acodes : mem_arr 4 DPImg.psegs M (S + 16 + o_codes) N_CODES (arr_get tbl))
    by (unfold o_codes, N_CODES; replace (S + 16 + 1368) with (S + 1384) by lia; apply cells_mem_arr; [lia | lia | lia | lia | exact Ccodes]).
  assert (Awork : mem_arr 2 DPImg.psegs M (S + 16 + o_work) N_WORK (arr_get work))
    by (unfold o_work, N_WORK; replace (S + 16 + 792) with (S + 808) by lia; apply cells_mem_arr; [lia | lia | lia | lia | exact Cwork]).
  assert (Anx : mem_u64 DPImg.psegs M (S + 16 + o_next) (S + 16 + o_codes + 4 * nx))
    by (unfold o_next, o_codes; replace (S + 16 + 144) with (S + 160) by lia; replace (S + 16 + 1368 + 4 * nx) with (S + 1384 + 4 * nx) by lia;
        apply (proj2 (mem_u64_cell DPImg.psegs M _ _)); exact Cnx).
  assert (Apb : mem_u32 DPImg.psegs M pb bits) by (apply (proj2 (mem_u32_cell DPImg.psegs M _ _)); exact Cpb).
  (* [comment removed for export] *)
  set (r := inflate_table ty lens lo codes tbl nx bits work).
  set (r' := inflate_table ty (arr_init N_LENS (arr_get lens)) lo codes (arr_init N_CODES (arr_get tbl)) nx bits (arr_init N_WORK (arr_get work))).
  pose proof (inflate_table_aeq ty lens (arr_init N_LENS (arr_get lens)) lo codes tbl (arr_init N_CODES (arr_get tbl)) nx bits work (arr_init N_WORK (arr_get work))
                (aeq_init_get _ _ Llen) (aeq_init_get _ _ Ltbl) (aeq_init_get _ _ Lwork)) as AQ.
  fold r r' in AQ.
  pose proof (inflate_table_lengths ty lens lo codes tbl nx bits work) as LEN. cbv zeta in LEN. fold r in LEN.
  destruct r as [[[[rv T] tab] b] W] eqn:Er. destruct r' as [[[[rv' T'] tab'] b'] W'] eqn:Er'.
  destruct AQ as (Erv & Etab & Eb & AT & AW). subst rv' tab' b'.
  cbn [fst snd] in LEN. destruct LEN as [LT LW].
  (* [comment removed for export] *)
  set (Q := fun c : config => exists (R' : tree Z) (M' : word -> option byte) (cf' wf' : Z -> Z),
    c = zcfg DPImg.psegs (bv_unsigned ra) (zupd R' []) M' MD0
    /\ zget R' kA0 = rv /\ (rv = 0 \/ rv = 1 \/ rv = -1)
    /\ (forall i, 0 <= i < N_CODES -> cf' i = arr_get T' i) /\ (forall i, 0 <= i < N_WORK -> wf' i = arr_get W' i)
    /\ (forall i, 0 <= i < N_CODES -> 0 <= cf' i < 4294967296) /\ (forall i, 0 <= i < N_WORK -> 0 <= wf' i < 65536)
    /\ mpostL DPImg.psegs M M' (it_fp (S + 16) pb usp 192)
    /\ mem_arr 2 DPImg.psegs M' (S + 16 + o_lens) N_LENS (arr_get lens) /\ mem_arr 4 DPImg.psegs M' (S + 16 + o_codes) N_CODES cf' /\ mem_arr 2 DPImg.psegs M' (S + 16 + o_work) N_WORK wf'
    /\ mem_u64 DPImg.psegs M' (S + 16 + o_next) (S + 16 + o_codes + 4 * tab) /\ mem_u32 DPImg.psegs M' pb b
    /\ kept_eq Rb [] R').
  assert (HR : realizes DPImg.psegs (zcfg DPImg.psegs A_ITABLE (zupd Rb []) M MD0) Q).
  { pose proof itable_s as IT. unfold itable_spec_at in IT. rewrite R_segs_s6p in IT.
    eapply (IT Rb [] M MD0 Q ty (S + 16) lo codes nx bits pb usp (bv_unsigned ra) (usp - 192) (arr_get lens) (arr_get tbl) (arr_get work) MD0_halted
              LA0 LA1 LA2 LA3 LA4 LA5 LSP LRA Hret ltac:(rewrite two64_eq; exact Bra)).
    - unfold o_lenbits, o_distbits. lia.
    - replace (S + 16) with (S + 1 * 16) by lia. rewrite Z.mod_add by lia. exact HS16.
    - lia.
    - unfold STATE_SIZE. lia.
    - lia.
    - unfold DEXT_ADDR. lia.
    - lia.
    - exact Husp16.
    - unfold ZSEP, STATE_SIZE, ROM_LO_ALL, DEXT_ADDR. lia.
    - exact Wf.
    - exact Wp.
    - exact Alens.
    - exact Acodes.
    - exact Awork.
    - exact Anx.
    - exact Apb.
    - exact Tlb.
    - exact Tle.
    - exact Tdb.
    - exact Tde.
    - unfold N_LENS. exact Blens.
    - unfold N_CODES. exact Btbl.
    - unfold N_WORK. exact Bwork.
    - exact Hlo0.
    - unfold N_LENS. exact Hloc.
    - lia.
    - lia.
    - exact Hl15.
    - exact HtyC.
    - exact HtyD.
    - exact HtyL.   (* s1 (p12, lext 203): the LENS bound, for the read range *)
    - lia.
    - lia.
    - exact Hnx0.
    - unfold N_CODES. exact Hroom.
    - (* [comment removed for export] *)
      intros R' M' cf' wf'. cbv zeta. fold r'. rewrite Er'. cbn [it_ret it_tbl it_work it_table it_bits fst snd].
      intros Q1 Q2 Q3 Q4 Q5 Q6 Q7 Q8 Q9 Q10 Q11 Q12 Q13.
      apply rz_now. subst Q. cbv beta. exists R', M', cf', wf'. split; [reflexivity|].
      repeat (split; [assumption|]). exact Q13. }
  (* [comment removed for export] *)
  destruct HR as (ms' & RUN & HQ). subst Q. cbv beta in HQ. cbn [cfg_ms cfg_model zcfg] in RUN, HQ.
  destruct HQ as (R' & M' & cf' & wf' & E & Q1 & Q2 & Q3 & Q4 & Q5 & Q6 & Q7 & Q8 & Q9 & Q10 & Q11 & Q12 & KE).
  unfold zcfg in E. injection E as E1. subst ms'.
  unfold zst in RUN. cbn [zupd] in RUN. subst Rb. rewrite zden_zlift in RUN. rewrite (w64_of_word ra) in RUN.
  change (w64 A_ITABLE) with (zw A6P_ITABLE) in RUN. change (seg_rom DPImg.psegs) with s6p_rom in RUN.
  exists (zden (zupd R' [])), M'.
  assert (GET : forall (rg : reg) k v, bv_eqb rg 0%bv = false -> bv_key rg = k -> zget R' k = v -> getr (zden (zupd R' [])) rg = zw v).
  { intros rg k v Hr Hk Hv. cbn [zupd]. rewrite (getr_zkey R' rg Hr), Hk, Hv. reflexivity. }
  unfold it_ret, it_tbl, it_work, it_table, it_bits. cbn [fst snd].
  split; [exact RUN|].
  split; [exact (GET 10%bv kA0 rv eq_refl eq_refl Q1)|].
  split; [exact Q2|].
  split.
  { (* [comment removed for export] *) destruct KE as (KSP & _). apply (GET 2%bv kSP usp eq_refl eq_refl). rewrite KSP. exact LSP. }
  split.
  { (* [comment removed for export] *)
    apply (frame_of_keeps [2; 3; 4; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv it_clob6p R (zden (zupd R' []))); [| exact it_keeps_cover].
    destruct KE as (KSP & KGP & KTP & K0 & K1 & K2 & K3 & K4 & K5 & K6 & K7 & K8 & K9 & K10 & K11).
    assert (KEEP : forall (r0 : reg) k, bv_eqb r0 0%bv = false -> bv_key r0 = k -> zget R' k = zget_l (zlift R) [] k -> getr (zden (zupd R' [])) r0 = getr R r0).
    { intros r0 k Hr0 Hk HQk. cbn [zupd]. rewrite (getr_zkey R' r0 Hr0), Hk, HQk, <- Hk, (Gk r0 Hr0). apply w64_of_word. }
    intros r0 Hr0. cbn [In] in Hr0.
    repeat (destruct Hr0 as [<- | Hr0];
      [ eapply KEEP; [ reflexivity | reflexivity
                     | first [ exact KSP | exact KGP | exact KTP | exact K0 | exact K1 | exact K2 | exact K3 | exact K4 | exact K5
                             | exact K6 | exact K7 | exact K8 | exact K9 | exact K10 | exact K11 ] ] |]).
    destruct Hr0. }
  split; [unfold o_lens, N_LENS in Q8; replace (S + 16 + 152) with (S + 168) in Q8 by lia; exact (mem_arr_cells DPImg.psegs 2 M' _ _ _ Q8)|].
  split.
  { unfold o_codes, N_CODES in Q9. replace (S + 16 + 1368) with (S + 1384) in Q9 by lia.
    apply (cells_extf M' _ _ _ _ cf'); [exact (mem_arr_cells DPImg.psegs 4 M' _ _ _ Q9)|].
    intros i Hi. rewrite (Q3 i Hi). symmetry. apply (proj2 AT). }
  split.
  { unfold o_work, N_WORK in Q10. replace (S + 16 + 792) with (S + 808) in Q10 by lia.
    apply (cells_extf M' _ _ _ _ wf'); [exact (mem_arr_cells DPImg.psegs 2 M' _ _ _ Q10)|].
    intros i Hi. rewrite (Q4 i Hi). symmetry. apply (proj2 AW). }
  split; [unfold o_next, o_codes in Q11; replace (S + 16 + 144) with (S + 160) in Q11 by lia;
          replace (S + 16 + 1368 + 4 * tab) with (S + 1384 + 4 * tab) in Q11 by lia; exact (proj1 (mem_u64_cell DPImg.psegs M' _ _) Q11)|].
  split; [exact (proj1 (mem_u32_cell DPImg.psegs M' _ _) Q12)|].
  split; [rewrite LT; exact Ltbl|]. split; [rewrite LW; exact Lwork|].
  split; [intros i Hi; rewrite (proj2 AT), <- (Q3 i Hi); apply Q5; exact Hi|].
  split; [intros i Hi; rewrite (proj2 AW), <- (Q4 i Hi); apply Q6; exact Hi|].
  split.
  { (* [comment removed for export] *)
    intros R0.
    pose proof (tab_ok_of_shape ty lens lo codes tbl nx bits work ltac:(lia)
                  ltac:(intros i Hi; split; [pose proof (Blens (lo + i) ltac:(lia)); lia | apply Hl15; exact Hi])
                  HtyC HtyD Hbits Hnx0 ltac:(rewrite Ltbl; exact Hroom) ltac:(rewrite Lwork; lia)) as TS.
    cbv zeta in TS. fold (inflate_table ty lens lo codes tbl nx bits work) in TS.
    replace (inflate_table ty lens lo codes tbl nx bits work) with (rv, T, tab, b, W) in TS by (symmetry; exact Er).
    cbn [fst snd] in TS. destruct (TS R0) as (_ & B1 & T1 & _ & _).
    split; [exact B1|]. assert (2 <= 2 ^ b) by (change 2 with (2 ^ 1) at 1; apply Z.pow_le_mono_r; lia). lia. }
  split; [pose proof (msteps_mem_grows DPImg.psegs _ _ RUN) as G; cbn [ms_mem] in G; exact G|].
  (* [comment removed for export] *)
  intros x N1 N2 N3 N4. destruct Q7 as [AG _]. apply AG. unfold it_fp, o_next, o_work, o_codes, N_WORK, N_CODES. cbn [outside_all].
  repeat split; lia.
Qed.
End FXG.
