(* SPDX-License-Identifier: MIT *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require AddrPS.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.spec.zmodel Require Import Prog ZIface InflateState InflateFast InflateArms Inflate InfBack.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P Require DPSImg.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.D6P Require Import Segs6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.P.J6P Require Import InflRod6p.
From OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Driver.Spec.DslSpec Require ZArmsGen.
Import ListNotations.
Local Open Scope Z_scope.
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.sysfail_fuzzer.lib.Model.PropExec.FPState}.

 
Definition pcb_ib : Z := AddrPS.f_inflateBack.
Definition pcb_disp : Z := (addr! (AddrPS.f_inflateBack + 0x124)).     
Definition pcb_leave : Z := (addr! (AddrPS.f_inflateBack + 0xea4)).    
Definition pcb_ret : Z := (addr! (AddrPS.f_inflateBack + 0xed8)).      
 
Definition pcb_arm (m : Z) : Z :=
  if m =? TYPE then (addr! (AddrPS.f_inflateBack + 0x154))
  else if m =? STORED then (addr! (AddrPS.f_inflateBack + 0x1dc))
  else if m =? TABLE then (addr! (AddrPS.f_inflateBack + 0x17c))
  else if m =? LEN then (addr! (AddrPS.f_inflateBack + 0x8a4))
  else if m =? DONE then (addr! (AddrPS.f_inflateBack + 0xf48))
  else if m =? BAD then (addr! (AddrPS.f_inflateBack + 0xf3c))
  else pcb_leave.
Definition IB_FRAME : Z := 240.
 
Definition ib_saved : list (Z * Z) :=
  [(1, 232); (8, 224); (9, 216); (18, 208); (19, 200); (20, 192); (21, 184); (22, 176); (23, 168);
   (24, 160); (25, 152); (26, 144); (27, 136)].

 
Definition ib_msg_addr (m : Z) : Z :=
  if m =? MSG_NULL then 0
  else if m =? MSG_invalid_code_lengths_set then AddrPS.a_inflateBack_4
  else if m =? MSG_invalid_stored_block_lengths then AddrPS.a_inflateBack_3
  else if m =? MSG_too_many_length_or_distance_symbols then AddrPS.a_inflateBack_2
  

  else if m =? MSG_invalid_block_type then AddrPS.a_inflateBack_5
  else if m =? MSG_invalid_literal_lengths_set then AddrPS.a_inflateBack_6
  else if m =? MSG_invalid_code_missing_end_of_block then AddrPS.a_inflateBack_7
  else if m =? MSG_invalid_distances_set then AddrPS.a_inflateBack_8
  else if m =? MSG_invalid_literal_length_code then AddrPS.a_inflateBack_10
  else if m =? MSG_invalid_distance_too_far_back then AddrPS.a_inflateBack_12
  else if m =? MSG_invalid_distance_code then AddrPS.a_inflateBack_11
  else if m =? MSG_invalid_bit_length_repeat then AddrPS.a_inflateBack_9
  else 0.

 
Record ibcv : Type := IBCV {
  bc_sp : Z;               
  bc_R0 : bvmap 5 word;    
  bc_ZP : Z;               
  bc_S : Z;                
  bc_CP : Z;               
  bc_W : Z;                
  bc_WN : Z;               
  bc_NIN : Z;              
  bc_INP : Z;              
  bc_INN : Z;              
  bc_NN : Z                 }.

Section Ctx.
  Variable v : ibcv.
  Local Abbreviation sp := (bc_sp v). Local Abbreviation R0 := (bc_R0 v). Local Abbreviation ZP := (bc_ZP v).
  Local Abbreviation S := (bc_S v). Local Abbreviation CP := (bc_CP v). Local Abbreviation W := (bc_W v).
  Local Abbreviation WN := (bc_WN v). Local Abbreviation NIN := (bc_NIN v). Local Abbreviation INP := (bc_INP v).
  Local Abbreviation INN := (bc_INN v). Local Abbreviation NN := (bc_NN v).
  Local Abbreviation FR := (sp - IB_FRAME).

   
  Record ibctx : Prop := IBCTX {
    bx_ret : bv_unsigned (getr R0 1) mod 2 = 0;
     
    bx_sp : AddrPS.img_hi + IB_FRAME + 4096 <= sp /\ sp < 2 ^ 63 /\ sp mod 16 = 0 /\ sp <= 2 ^ 47;
    bx_ZP : 0 < ZP /\ ZP + 112 < 2 ^ 63 /\ ZP mod 8 = 0;
    bx_S : 0 < S /\ S + 7176 < 2 ^ 63 /\ S mod 16 = 0;
    bx_CP : 0 < CP /\ CP + 48 < 2 ^ 63 /\ CP mod 8 = 0;
    bx_W : 0 < W /\ W + WN < 2 ^ 63 /\ 0 < WN < 2 ^ 31;
    bx_d_fZ : ZP + 112 <= FR - 4096 \/ sp <= ZP;
    bx_d_fS : S + 7176 <= FR - 4096 \/ sp <= S;
    bx_d_fC : CP + 48 <= FR - 4096 \/ sp <= CP;
    bx_d_fW : W + WN <= FR - 4096 \/ sp <= W;
    bx_d_ZS : ZP + 112 <= S \/ S + 7176 <= ZP;
    bx_d_ZC : ZP + 112 <= CP \/ CP + 48 <= ZP;
    bx_d_ZW : ZP + 112 <= W \/ W + WN <= ZP;
    bx_d_SC : S + 7176 <= CP \/ CP + 48 <= S;
    bx_d_SW : S + 7176 <= W \/ W + WN <= S;
    bx_d_CW : CP + 48 <= W \/ W + WN <= CP;
     
    bx_INP : 0 < INP /\ INP + INN < 2 ^ 63 /\ 0 <= INN < 2 ^ 31;
    bx_d_If : INP + INN <= FR - 4096 \/ sp <= INP;
    bx_d_IZ : INP + INN <= ZP \/ ZP + 112 <= INP;
    bx_d_IS : INP + INN <= S \/ S + 7176 <= INP;
    bx_d_IC : INP + INN <= CP \/ CP + 48 <= INP;
    bx_d_IW : INP + INN <= W \/ W + WN <= INP;
    

    bx_o_Z : AddrPS.img_hi <= ZP;
    bx_o_C : AddrPS.img_hi <= CP;
    bx_o_S : S + 7176 <= AddrPS.img_lo \/ AddrPS.img_hi <= S;
    bx_o_W : W + WN <= AddrPS.img_lo \/ AddrPS.img_hi <= W;
     
    bx_NIN : 0 <= NIN /\ NIN + NN < 2 ^ 63 /\ 0 <= NN < 2 ^ 31 /\ (0 < NN -> 0 < NIN);
    bx_d_Nf : NIN + NN <= FR - 4096 \/ sp <= NIN;
    bx_d_NZ : NIN + NN <= ZP \/ ZP + 112 <= NIN;
    bx_d_NS : NIN + NN <= S \/ S + 7176 <= NIN;
    bx_d_NC : NIN + NN <= CP \/ CP + 48 <= NIN;
    bx_d_NW : NIN + NN <= W \/ W + WN <= NIN;
     
    bx_Sbelow : S + 7176 <= FR - 4096 }.

   
  Definition ibframe (M : word -> option byte) : Prop :=
    (forall r o, In (r, o) ib_saved -> cell DPSImg.psegsS M (FR + o) 8 (bv_unsigned (getr R0 (Z_to_bv 5 r))))
    

    /\ cell DPSImg.psegsS M (FR + 120) 8 CP /\ cell DPSImg.psegsS M (FR + 80) 8 CP
    /\ True
    /\ cell DPSImg.psegsS M (FR + 96) 8 BAD /\ cell DPSImg.psegsS M (FR + 64) 8 TYPE /\ cell DPSImg.psegsS M (FR + 112) 8 (- TYPE)
    /\ cell DPSImg.psegsS M (FR + 56) 8 (S + 1384) /\ cell DPSImg.psegsS M (FR + 40) 8 (S + 808)
    /\ cell DPSImg.psegsS M (FR + 72) 8 (S + 160) /\ cell DPSImg.psegsS M (FR + 24) 8 (S + 140)
    /\ cell DPSImg.psegsS M (FR + 48) 8 (S + 136) /\ cell DPSImg.psegsS M (FR + 32) 8 STORED
    /\ True /\ cell DPSImg.psegsS M (FR + 88) 8 65535
     
    /\ cell DPSImg.psegsS M (FR + 104) 8 AddrPS.a_inflateBack_1.

   
  

  Definition IBFIX (R : bvmap 5 word) : Prop :=
    getr R 2 = zw FR /\ getr R 19 = zw S /\ getr R 23 = zw AddrPS.f_ib_in /\ getr R 27 = zw ZP
    /\ getr R 24 = zw (S + 168) /\ getr R 9 = zw AddrPS.f_ib_out
    /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4.
   
  Definition IBVARS (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 18 = zw (ir_hold r) /\ getr R 22 = zw (ir_bits r) /\ getr R 21 = zw (ir_have r)
    /\ getr R 26 = zw (W + ir_put r) /\ getr R 20 = zw (ir_left r).
   
  #[using="v"]
  Definition IBVARSL (w : iw) (R : bvmap 5 word) : Prop :=
    let r := w_r w in
    getr R 21 = zw (ir_have r) /\ getr R 20 = zw (ir_left r).
  

  

  Definition IBFIXL (R : bvmap 5 word) : Prop :=
    getr R 2 = zw FR /\ getr R 19 = zw S /\ getr R 23 = zw AddrPS.f_ib_in /\ getr R 27 = zw ZP
    /\ (getr R 24 = zw (S + 168) /\ getr R 9 = zw AddrPS.f_ib_out) /\ getr R 3 = getr R0 3 /\ getr R 4 = getr R0 4.
  Lemma IBFIX_L : forall R, IBFIX R -> IBFIXL R.
  Proof.
    intros R (F2 & F26 & F22 & F9 & F23 & F24 & F3 & F4). unfold IBFIXL.
    repeat split; assumption.
  Qed.
   
  Lemma IBFIXL_8 : forall R, IBFIXL R -> IBFIX R.
  Proof.
    intros R (F2 & F26 & F22 & F9 & (F23 & F24) & F3 & F4). unfold IBFIX.
    repeat (split; [assumption|]). assumption.
  Qed.

   
  Definition ibst : Type := @bst ZArmsGen.ib_inst ZArmsGen.ib_outst.
   
  Definition ib_codeptr (c : codeptr) : Z :=
    match c with
    | CDyn ofs => S + 1384 + 4 * ofs
    | CLenfix => AddrPS.d_infback__fixedtables__lenfix
    | CDistfix => AddrPS.d_infback__fixedtables__distfix
    end.
  Definition ibarrs (s : inflate_state) (M : word -> option byte) : Prop :=
    arr_len (is_lens s) = 320 /\ arr_len (is_work s) = 288 /\ arr_len (is_codes s) = 1444
    /\ cells DPSImg.psegsS M (S + 168) 2 2 320 (arr_get (is_lens s))
    /\ cells DPSImg.psegsS M (S + 808) 2 2 288 (arr_get (is_work s))
    /\ cells DPSImg.psegsS M (S + 1384) 4 4 1444 (arr_get (is_codes s))
    /\ (forall i, 0 <= i < 320 -> 0 <= arr_get (is_lens s) i < 65536)
    /\ (forall i, 0 <= i < 288 -> 0 <= arr_get (is_work s) i < 65536)
    /\ (forall i, 0 <= i < 1444 -> 0 <= arr_get (is_codes s) i < 2 ^ 32)
    /\ cell DPSImg.psegsS M (S + 80) 4 (is_wnext s) /\ cell DPSImg.psegsS M (S + 7160) 4 (is_sane s).

  Record IBMEM (b : ibst) (I0 : Z) (M : word -> option byte) : Prop := IBM {
    bm_rod : rod6p_clear M;
    bm_mode : cell DPSImg.psegsS M (S + 8) 4 (is_mode (w_s (b_w b)));
    bm_last : cell DPSImg.psegsS M (S + 12) 4 (is_last (w_s (b_w b)));
    bm_wsize : cell DPSImg.psegsS M (S + 72) 4 (is_wsize (w_s (b_w b)));
    bm_whave : cell DPSImg.psegsS M (S + 76) 4 (is_whave (w_s (b_w b)));
    bm_window : cell DPSImg.psegsS M (S + 88) 8 W;
    bm_win : cells DPSImg.psegsS M W 1 1 WN (arr_get (is_window (w_s (b_w b))));
    bm_in : cells DPSImg.psegsS M (I0 + ir_next (w_r (b_w b))) 1 1 (ir_have (w_r (b_w b)))
              (fun j => arr_get (ic_input (w_c (b_w b))) (ir_next (w_r (b_w b)) + j));
    bm_next : cell DPSImg.psegsS M (FR + 128) 8 (I0 + ir_next (w_r (b_w b)));
    bm_inrng : 0 <= ir_have (w_r (b_w b))
               /\ (ir_have (w_r (b_w b)) = 0
                   \/ (NIN <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= NIN + NN)
                   \/ (INP <= I0 + ir_next (w_r (b_w b)) /\ I0 + ir_next (w_r (b_w b)) + ir_have (w_r (b_w b)) <= INP + INN));
    bm_ctx : cell DPSImg.psegsS M CP 8 INP /\ cell DPSImg.psegsS M (CP + 8) 4 (zlength (snd (b_i b)))
             /\ cell DPSImg.psegsS M (CP + 12) 4 (if fst (b_i b) then 1 else 0)
             /\ cell DPSImg.psegsS M (CP + 16) 8 (ZArmsGen.ibo_total (b_o b)) /\ cell DPSImg.psegsS M (CP + 24) 8 (ZArmsGen.ibo_calls (b_o b))
             /\ cell DPSImg.psegsS M (CP + 32) 4 (ZArmsGen.ibo_stopped (b_o b)) /\ cell DPSImg.psegsS M (CP + 40) 8 (ZArmsGen.ibo_h (b_o b));
    bm_inp : fst (b_i b) = false ->
             zlength (snd (b_i b)) = INN /\ cells DPSImg.psegsS M INP 1 1 INN (arr_get (arr_of_list (snd (b_i b))));
    bm_zs : cell DPSImg.psegsS M (ZP + 48) 8 (ib_msg_addr (ic_msg (w_c (b_w b)))) /\ cell DPSImg.psegsS M (ZP + 56) 8 S;
    bm_tabs : is_mode (w_s (b_w b)) = LEN ->
      cell DPSImg.psegsS M (S + 120) 8 (ib_codeptr (is_lencode (w_s (b_w b))))
      /\ cell DPSImg.psegsS M (S + 128) 8 (ib_codeptr (is_distcode (w_s (b_w b))))
      /\ cell DPSImg.psegsS M (S + 136) 4 (is_lenbits (w_s (b_w b))) /\ cell DPSImg.psegsS M (S + 140) 4 (is_distbits (w_s (b_w b)))
      /\ (forall o, is_lencode (w_s (b_w b)) = CDyn o ->
                   cells DPSImg.psegsS M (S + 1384) 4 4 1444 (arr_get (is_codes (w_s (b_w b)))));
    bm_fr : ibframe M;
    bm_map_f : mapped M FR IB_FRAME;
    bm_map_Z : mapped M ZP 112;
    bm_map_S : mapped M S 7176;
    bm_map_W : mapped M W WN;
    bm_map_C : mapped M CP 48;
    bm_arrs : ibarrs (w_s (b_w b)) M }.

  Lemma ibarrs_same : forall (s s' : inflate_state) (M : word -> option byte),
    is_lens s' = is_lens s -> is_work s' = is_work s -> is_codes s' = is_codes s ->
    is_wnext s' = is_wnext s -> is_sane s' = is_sane s -> ibarrs s M -> ibarrs s' M.
  Proof. intros s s' M E1 E2 E3 E4 E5 H. unfold ibarrs in *. rewrite E1, E2, E3, E4, E5. exact H. Qed.

  Lemma ibarrs_agree : forall (F : franges) (s : inflate_state) (M M' : word -> option byte),
    0 < S -> S + 7176 < 2 ^ 63 -> agree_out F M M' ->
    disj_franges F (S + 80) 4 -> disj_franges F (S + 168) 6996 -> ibarrs s M -> ibarrs s M'.
  Proof.
    intros F s M M' HS HS2 HA D1 D2 (L1 & L2 & L3 & Cl & Cw & Cc & B1 & B2 & B3 & Cn & Cs).
    unfold ibarrs. split; [exact L1|]. split; [exact L2|]. split; [exact L3|].
    split; [eapply cells_agree_out; [exact HA | intros x Hx; apply D2; lia | lia | lia | lia | exact Cl]|].
    split; [eapply cells_agree_out; [exact HA | intros x Hx; apply D2; lia | lia | lia | lia | exact Cw]|].
    split; [eapply cells_agree_out; [exact HA | intros x Hx; apply D2; lia | lia | lia | lia | exact Cc]|].
    split; [exact B1|]. split; [exact B2|]. split; [exact B3|].
    split; [eapply cell_agree_out; [exact HA | intros x Hx; apply D1; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; lia
                                   | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact Cn]|].
    eapply cell_agree_out; [exact HA | intros x Hx; apply D2; cbn [Z.of_nat Pos.of_succ_nat Pos.succ] in Hx; lia
                           | lia | cbn [Z.of_nat Pos.of_succ_nat Pos.succ]; lia | exact Cs].
  Qed.

  Lemma ibarrs_wbytes : forall (s : inflate_state) (M : word -> option byte) (b : Z) (bs : list byte),
    0 < S -> S + 7176 < 2 ^ 63 -> 0 <= b -> b + Z.of_nat (length bs) <= 2 ^ 64 ->
    (b + Z.of_nat (length bs) <= S + 80 \/ S + 88 <= b) -> (b + Z.of_nat (length bs) <= S + 168 \/ S + 7164 <= b) ->
    ibarrs s M -> ibarrs s (wbytes M (zw b) bs).
  Proof.
    intros s M b bs HS HS2 Hb Hbn D1 D2 H.
    apply (ibarrs_agree [(b, Z.of_nat (length bs))] s M); [exact HS | exact HS2 | | | | exact H].
    - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | intros x Hx; cbn [in_franges]; lia].
    - intros x Hx Hin. cbn [in_franges] in Hin. lia.
    - intros x Hx Hin. cbn [in_franges] in Hin. lia.
  Qed.

  

  Lemma ibframe_agree : forall (F : franges) (M M' : word -> option byte),
    0 <= FR -> sp <= 2 ^ 63 -> agree_out F M M' ->
    (forall a n, (FR <= a /\ a + n <= FR + 128) \/ (FR + 136 <= a /\ a + n <= sp) -> disj_franges F a n) ->
    ibframe M -> ibframe M'.
  Proof.
    intros F M M' H0 H1 HA Dj
      (Fsv & F120 & F72 & F80 & F96 & F64 & F112 & F56 & F32 & F48 & F8 & F40 & F24 & F16 & F88 & F104).
    unfold ibframe, IB_FRAME in *.
    split.
    { intros q o Hq. pose proof (Fsv q o Hq) as Fq.
      assert (Ho : 136 <= o <= 232).
      { clear - Hq. cbn in Hq. repeat (destruct Hq as [Hq|Hq]; [injection Hq as _ <-; lia|]). contradiction. }
      eapply cell_agree_out; [exact HA | apply Dj; lia | lia | lia | exact Fq]. }
     
    repeat match goal with |- _ /\ _ => split end;
      first [exact I | eapply cell_agree_out; [exact HA | apply Dj; lia | lia | lia | eassumption]].
  Qed.

  

  Definition ib_mframe (M M' : word -> option byte) : Prop :=
    (forall x : word, M x <> None -> M' x <> None)
    /\ (forall x : word, ~ (FR - 4096 <= bv_unsigned x < sp) -> ~ (S <= bv_unsigned x < S + 7176) ->
          ~ (ZP <= bv_unsigned x < ZP + 56) ->
          ~ ((CP + 12 <= bv_unsigned x < CP + 36) \/ (CP + 40 <= bv_unsigned x < CP + 48)) ->
          ~ (W <= bv_unsigned x < W + WN) ->
          M' x = M x).

  

  Definition ib_arm_post {A : Type} (res : @bres ZArmsGen.ib_inst ZArmsGen.ib_outst A) (M : word -> option byte)
             (R' : bvmap 5 word) (M' : word -> option byte) (pc' : Z) : Prop :=
    ib_mframe M M' /\
    match res with
    | BOk _ _ b' => pc' = pcb_disp /\ (exists I0', IBMEM b' I0' M') /\ IBFIX R' /\ IBVARS (b_w b') R'
                  /\ getr R' 10 = zw (is_mode (w_s (b_w b')))
    | BOut _ b' => pc' = pcb_leave /\ (exists I0', IBMEM b' I0' M') /\ IBFIXL R' /\ IBVARSL (b_w b') R'
                 /\ getr R' 25 = zw (ir_ret (w_r (b_w b')))
                 /\ getr R' 8 = zw (if ir_ret (w_r (b_w b')) =? Z_STREAM_END then 1 else 0)
    end.
End Ctx.
End FXG.

 
Ltac arrs_w H :=
  lazymatch goal with
  | |- ibarrs _ _ (wbytes _ _ _) =>
      apply ibarrs_wbytes; [lia | lia | lia | rewrite ?length_Z_to_le_bytes; lia | rewrite ?length_Z_to_le_bytes; lia
                           | rewrite ?length_Z_to_le_bytes; lia | arrs_w H]
  | |- _ => exact H
  end.
