(*         (Part D, the plain twins,           ): deflate_stored on the dsl PLAIN image (D6P), the kit and the loop head
   blocks. P's deflate_stored (AddrP.f_deflate_stored, 0x7c0 bytes) is efl's, modulo relocation; it is NOT the UBSan
   one, so this walk is the D6U walk (the DeflStored6u files) redone on the P code: flush_pending and read_buf are inlined, the
   frame is 160 bytes, and the loop's constants live in frame slots, not in callee-saved registers.
   Frame: K = 192 = 160 + 32 (the deepest callee frame: _tr_stored_block and adler32 take 32), FR = 160.
           (E14c-P): K is now 240 = 160 + 80, crc32_z's frame at wrap 2.
   Registers kept (HREGS): s0 = S, sp = SP = sp - 160, s8 = 0xffff (MAX_STORED), s9 = S + 5928 (matches; insert at +4,
   bi_valid at +12, high_water at +16). Frame slots (FRM), written by the prologue: SP+0 = flush - 4, SP+8 = avail_in at
   entry (lw: sign-extended), SP+16 = 1 until the last block (then 0), SP+24 = (flush <> 4), SP+32 = flush,
   SP+40 = flush ^ 4, SP+48 = min_block. NEW.
              (          , zlib 1.4; listing                                               , deflate_stored at deflate+0xdbc,
                           ): the 1.4 code keeps s0 = S, s7 = s10 = S + 5928 (s7 is reused for strm in the inlined
   flush_pending, +0x218 .. +0x298, and set back from s10), s8 = 0xffff (MAX_STORED), s9 = 0xfffe; the frame slots are
   SP+8 = used (avail_in at entry, lw: sign-extended), SP+16 = 1 until the last block (then 0), SP+24 = flush,
   SP+32 = (flush <> Z_NO_FLUSH), SP+40 = min_block (sext.w), SP+48 = (flush == Z_FINISH); SP+0 is not written.
   The loop's len / all / break blocks follow zlib 1.4 (`all = len >= left && len - left == avail_in`). *)

From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require AddrP.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import
  BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import
  PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP Require DPImg.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DP.Zd Require Import DS6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import DeflSlow6_1p DeflSlow6_2p DeflSlow6_3p DeflSlow6_4p DeflSlow6_5p DeflSlow6_5bp DeflSlow6_6p DeflSlow6_7p DeflSlow6_Mp.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import CalleeKits6_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreesTab TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P Require Import Segs6p Callee6p TreesRod6p TreesApi6p TrStored6p TrFlushBits6p
  DeflBlkApi6p DeflKit6p.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require LiaFastL.   (*                     step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*                     step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*                     step 1 *)
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

(*         (E14c-P): 160 + 80, crc32_z's frame below deflate_stored's at wrap 2 (was 192: adler32's 32) *)
Definition DSTORED_FRAME6p : Z := 240.
Definition DSTORED_FR6p : Z := 160.

(* a 2-aligned base plus a doubled index stays 2-aligned (D6U/Lmatch6u_run's helper; D6S has none) *)
Lemma even_plus_shl1 : forall p i, p mod 2 = 0 -> 0 <= p -> 0 <= i -> (p + i * 2 ^ 1) mod 2 ^ 1 = 0.
Proof using .
  intros p i Hp H0 Hi. change (2 ^ 1) with 2.
  rewrite Z.add_mod, Hp, Z.mod_mul by lia. reflexivity.
Qed.

(* stops: every block boundary of deflate_stored and the five callees (                       the 1.4 code's) *)
Definition dsCp : cfg :=
  CFG dfFB [] [EVar 1%nat]
      [(addr! (AddrP.f_deflate_stored + 0xa4)); (addr! (AddrP.f_deflate_stored + 0xb4)); (addr! (AddrP.f_deflate_stored + 0xb8));
       (addr! (AddrP.f_deflate_stored + 0xd8)); (addr! (AddrP.f_deflate_stored + 0x100)); (addr! (AddrP.f_deflate_stored + 0x104));
       (addr! (AddrP.f_deflate_stored + 0x11c)); (addr! (AddrP.f_deflate_stored + 0x154)); (addr! (AddrP.f_deflate_stored + 0x15c));
       (addr! (AddrP.f_deflate_stored + 0x184)); (addr! (AddrP.f_deflate_stored + 0x188)); (addr! (AddrP.f_deflate_stored + 0x194));
       (addr! (AddrP.f_deflate_stored + 0x1b0)); (addr! (AddrP.f_deflate_stored + 0x1cc)); (addr! (AddrP.f_deflate_stored + 0x228));
       (addr! (AddrP.f_deflate_stored + 0x24c)); (addr! (AddrP.f_deflate_stored + 0x294)); (addr! (AddrP.f_deflate_stored + 0x2a4));
       (addr! (AddrP.f_deflate_stored + 0x2d0)); (addr! (AddrP.f_deflate_stored + 0x30c)); (addr! (AddrP.f_deflate_stored + 0x348));
       (addr! (AddrP.f_deflate_stored + 0x370)); (addr! (AddrP.f_deflate_stored + 0x374)); (addr! (AddrP.f_deflate_stored + 0x37c));
       (addr! (AddrP.f_deflate_stored + 0x388)); (addr! (AddrP.f_deflate_stored + 0x3a0)); (addr! (AddrP.f_deflate_stored + 0x3b0));
       (addr! (AddrP.f_deflate_stored + 0x3f4)); (addr! (AddrP.f_deflate_stored + 0x418)); (addr! (AddrP.f_deflate_stored + 0x43c));
       (addr! (AddrP.f_deflate_stored + 0x480)); (addr! (AddrP.f_deflate_stored + 0x498)); (addr! (AddrP.f_deflate_stored + 0x4bc));
       (addr! (AddrP.f_deflate_stored + 0x4c0)); (addr! (AddrP.f_deflate_stored + 0x4f0)); (addr! (AddrP.f_deflate_stored + 0x4f8));
       (addr! (AddrP.f_deflate_stored + 0x53c)); (addr! (AddrP.f_deflate_stored + 0x568)); (addr! (AddrP.f_deflate_stored + 0x5ac));
       (addr! (AddrP.f_deflate_stored + 0x5d4)); (addr! (AddrP.f_deflate_stored + 0x5d8)); (addr! (AddrP.f_deflate_stored + 0x5e8));
       (addr! (AddrP.f_deflate_stored + 0x5ec));
       (addr! (AddrP.f_deflate_stored + 0x62c)); (addr! (AddrP.f_deflate_stored + 0x644)); (addr! (AddrP.f_deflate_stored + 0x6c4));
       (addr! (AddrP.f_deflate_stored + 0x704)); (addr! (AddrP.f_deflate_stored + 0x720)); (addr! (AddrP.f_deflate_stored + 0x744));
       (addr! (AddrP.f_deflate_stored + 0x78c)); (addr! (AddrP.f_deflate_stored + 0x7a4));
       AddrP.f__tr_stored_block; AddrP.f__tr_flush_bits; AddrP.f_memcpy; AddrP.f_adler32; AddrP.f_crc32] [].

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word) (sp : Z).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation INP := (zp_in zp).
Local Abbreviation OUTB := (zp_out zp).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation lbs := (ds_lit_bufsize ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation ILEN := (arr_len (cs_input (ds_strm ds))).
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 160).
Hypothesis HH : DKH ROM mem S p zp ds flush ra sp DSTORED_FRAME6p DSTORED_FR6p.
Local Abbreviation DI := (DeflKit6p.DI ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation BRm := (BR DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc (DeflKit6p.Fd S p zp ds sp DSTORED_FRAME6p) mem S p PBL).
Local Abbreviation RZ := (DeflKit6p.RZ ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GD := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GD S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation GDo := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.GDo S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).
Local Abbreviation DI_eqst := (DeflKit6p.DI_eqst ROM mem S p zp ds sp DSTORED_FRAME6p DSTORED_FR6p).

Let HL : ZRH6p DSTORED_FRAME6p mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.
Let HRL : rom_local6p ROM := dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH.

(* ------------------------------------------------------------------ *)
(* Register and frame invariants (set by the prologue) *)
(* ------------------------------------------------------------------ *)

Local Abbreviation USEDX := (szwrap 32 (cs_avail_in (ds_strm ds))).
Local Abbreviation MINB := (wrap32 (MIN (ds_pending_buf_size ds - 5) (ds_w_size ds))).
Local Abbreviation NZF := (if flush =? 0 then 0 else 1).  (* 1.4: SP+32 = (flush <> Z_NO_FLUSH) *)
Local Abbreviation F4 := (if flush =? 4 then 1 else 0).  (* 1.4: SP+48 = (flush == Z_FINISH) *)

(* 1.4: s0 = S, sp = SP, s7 = S + 5928 (set back from s10 after the inlined flush_pending), s8 = 0xffff, s9 = 0xfffe,
   s10 = S + 5928 *)
Definition HREGS (R : bvmap 5 word) : Prop :=
  getr R 8 = zw S /\ getr R 2 = zw SP /\ getr R 23 = zw (S + 5928) /\ getr R 24 = zw 65535 /\ getr R 25 = zw 65534
  /\ getr R 26 = zw (S + 5928).

Lemma HREGS_via : forall R R' L,
  HREGS R -> (forall r : reg, reg_in r L = false -> getr R' r = getr R r) ->
  forallb (fun r : reg => negb (reg_in r L)) [8; 2; 23; 24; 25; 26]%bv = true ->
  HREGS R'.
Proof using .
  intros R R' L (A8 & A2 & A23 & A24 & A25 & A26) Hfr Hl.
  cbn [forallb] in Hl. rewrite !Bool.andb_true_iff, !Bool.negb_true_iff in Hl.
  destruct Hl as (X8 & X2 & X23 & X24 & X25 & X26 & _).
  unfold HREGS. rewrite !Hfr by assumption.
  repeat split; assumption.
Qed.

Local Abbreviation HREGS_via3 := HREGS_via.

(* the frame slots; [ln] = SP+16, 1 until the last block is emitted *)
Definition FRM (ln : Z) (m : word -> option byte) : Prop :=
  cell DPImg.psegs m (SP + 8) 8 (USEDX mod 2 ^ 64) /\ cell DPImg.psegs m (SP + 16) 8 ln
  /\ cell DPImg.psegs m (SP + 24) 8 flush /\ cell DPImg.psegs m (SP + 32) 8 NZF
  /\ cell DPImg.psegs m (SP + 40) 8 MINB /\ cell DPImg.psegs m (SP + 48) 8 F4.

Lemma FRM_keep : forall ln m1 m X, DI m1 m X -> FRM ln m1 -> FRM ln m.
Proof using HH.
  intros ln m1 m X HDI (A8 & A16 & A24 & A32 & A40 & A48).
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _). unfold DSTORED_FRAME6p in Hsp.
  unfold FRM.
  repeat split; (eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.top_keep _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | eassumption | unfold DSTORED_FR6p; lia | cbn; lia]).
Qed.

(* the pinned values' ranges: min_block <= w_size (the lz contract's SAFE carries it), flush in 0..5 *)
Hypothesis HMB : 0 <= MINB < 32769.
Lemma NZF_rng : 0 <= NZF < 2.
Proof using HMB. destruct (flush =? 0); lia. Qed.
Lemma F4_rng : 0 <= F4 < 2.
Proof using HMB. destruct (flush =? 4); lia. Qed.

(* pv: 32 = S, 33 = SP; block values from 34 *)
Definition HPINS : list (Z * expr) :=
  [(8, EVar 32%nat); (2, EVar 33%nat); (23, EAdd (EVar 32%nat) (ELit 5928)); (24, ELit 65535); (25, ELit 65534);
   (26, EAdd (EVar 32%nat) (ELit 5928))].

Definition dsVB : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63)].

Local Ltac unhide H := unfold hidden in H.
Local Ltac norm_sx H := rewrite ?le_bytes_sx32 in H.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac hregs_via HRG Hfr := apply (HREGS_via3 _ _ _ HRG Hfr); reflexivity.

Local Ltac nf := cbn [dfF].

Local Ltac rod_read :=
  lazymatch goal with
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get length_code_a ?i =>
      eapply (length_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_length_code R6p]; lia]
  | |- exists bs, rdn _ ?m (zw ?a) _ = Some bs /\ bytes_le_to_Z bs = arr_get dist_code_a ?i =>
      eapply (dist_code_read R6p DPImg.psegs m trod_ok6p ltac:(eassumption) i a); first [reflexivity | cbn [tr_dist_code R6p]; lia]
  end.

Local Ltac head_read :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = pb ?t ?i =>
      match goal with H : cells sg m ?P 2 2%nat ?len (arr_get t) |- _ =>
        eapply (pb_read2 sg m P len t i a H); [lia | arr_range_auto | lia] end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | nf; first [ assumption | lia
                        | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                          rewrite ?Z.mod_small by lia; lia ]
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; nf; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | apply even_plus_shl1; [assumption | lia | nf; lia]
            | nf; change (2 ^ 3) with 8 in *; change (2 ^ 1) with 2 in *; zcond_close
            | nf; head_read
            | nf; symex_read_auto
            | nf; rod_read
            | nf; symex_sok_auto
            | nf; symex_store_auto
            | intros; nf; first [apply pb_range | apply wb_range | apply Z.mod_pos_bound; lia | lia] ].

Local Ltac run_gen base fuel dirs rds pinsx vbx pvx X :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pins := eval vm_compute in (base ++ pinsx) in
  let vb := eval vm_compute in (dsVB ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6p_rom] =>
    symex DPImg.psegs dsCp fuel dirs rdv pins vb NoRegions pv NoVals
          (dfF (ds_window X) (ds_head X) (ds_dyn_ltree_fc X) (ds_dyn_dtree_fc X)) F0' (mkst regs pc m s6p_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac run fuel dirs rds pinsx vbx pvx X := run_gen HPINS fuel dirs rds pinsx vbx pvx X.

Local Ltac open_di HDI :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let Har := fresh "Har" in let MS := fresh "MS" in let MP := fresh "MP" in let Hpb := fresh "Hpb" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & Har & _ & Hpb & _ & MS & MP & _); unfold mapped, ds6p_SIZE, dsl_SIZE in MS, MP;
  unfold dsl_pendA in Hpb;
  let Cw := fresh "Cw" in let Cp := fresh "Cp" in let Ch := fresh "Ch" in let Zs := fresh "Zs" in
  let HRC := fresh "HRC" in let MF := fresh "MF" in let HC := fresh "HC" in
  pose proof HRZ as (Cw & Cp & Ch & Zs & _ & _ & (HRC & _ & _ & MF & _) & HC); unfold mapped in MF;
  let HRT := fresh "HRT" in let HGOT := fresh "HGOT" in pose proof (proj1 HRC) as HRT; pose proof (proj2 HRC) as HGOT; unfold got6p_clear in HGOT;
  let Lw := fresh "Lw" in let Lp := fresh "Lp" in let Lh := fresh "Lh" in
  let Ein := fresh "Ein" in let Eout := fresh "Eout" in let Hao := fresh "Hao" in let Hol := fresh "Hol" in
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol); rewrite Lw in Cw; rewrite Lp in Cp; rewrite Lh in Ch;
  let RF := fresh "RF" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as RF;
  let Hsp := fresh "Hsp" in let HS := fresh "HS" in let HW := fresh "HW" in let HPV := fresh "HPV" in let HHD := fresh "HHD" in
  let HPB := fresh "HPB" in let Hstrm := fresh "Hstrm" in let HOUT := fresh "HOUT" in let HIN := fresh "HIN" in
  destruct RF as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  let RODS := fresh "RODS" in pose proof (mapped_rod_apart R6p DPImg.psegs _ S 5968 trod_ok6p HRT MS ltac:(lia) ltac:(lia)) as RODS;
  let RODP := fresh "RODP" in pose proof (mapped_rod_apart R6p DPImg.psegs _ (p_pending_buf p) PBL trod_ok6p HRT MP ltac:(lia) ltac:(pose proof (wf_lbs _ HWF); lia)) as RODP;
  cbn [tr_lo tr_hi tr_sdesc R6p] in RODS, RODP; apply hide in RODS; apply hide in RODP;
  let Hfl := fresh "Hfl" in pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  let HGR := fresh "HGR" in pose proof HRZ as (_ & _ & _ & _ & _ & _ & (_ & _ & _ & _ & HGR) & _);
  let MWm := fresh "MWm" in let MPm := fresh "MPm" in let MHm := fresh "MHm" in let MZm := fresh "MZm" in
  let T := fresh "T" in
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 2 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MWm; cbv beta in MWm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 3 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MPm; cbv beta in MPm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 4 ltac:(lia)) as T; unfold ZRF in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MHm; cbv beta in MHm; clear T;
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGR x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let UO := fresh "UO" in pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO;
  let UHD := fresh "UHD" in let UPV := fresh "UPV" in let UW := fresh "UW" in
  pose proof (zrh_HD _ _ _ _ _ _ _ HL) as UHD; pose proof (zrh_PV _ _ _ _ _ _ _ HL) as UPV; pose proof (zrh_W _ _ _ _ _ _ _ HL) as UW;
  unfold DSTORED_FRAME6p in Hsp, MF.

Local Ltac apartF i j H :=
  pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6p_SIZE, zsl_SIZE, DSTORED_FRAME6p, DSTORED_FR6p in H.

Local Ltac open_hregs HRG :=
  let P8 := fresh "P8" in let P2 := fresh "P2" in let P23 := fresh "P23" in let P24 := fresh "P24" in
  let P25 := fresh "P25" in let P26 := fresh "P26" in
  pose proof HRG as (P8 & P2 & P23 & P24 & P25 & P26);
  pose proof NZF_rng; pose proof F4_rng.

(* the frame cells in m, from FRM on the DI base *)
Local Ltac open_frm HDI HF :=
  let F := fresh "F" in pose proof (FRM_keep _ _ _ _ HDI HF) as F;
  let F8 := fresh "F8" in let F16 := fresh "F16" in let F24 := fresh "F24" in
  let F32 := fresh "F32" in let F40 := fresh "F40" in let F48 := fresh "F48" in
  destruct F as (F8 & F16 & F24 & F32 & F40 & F48).

Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16 | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].

Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].

Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].

Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6p.DI _ ?mem ?S ?p ?zp ?ds ?sp _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPending => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_pending ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPendingOut ?off => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_pending_out ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X off a v H1 ltac:(lia) ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.D6P.DeflKit6p.DI_st_frame ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a bs H1 ltac:(lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.

Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.

Lemma szw_add_l : forall a b, szwrap 32 (szwrap 32 a + b) = szwrap 32 (a + b).
Proof using HMB. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zplus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zplus_mod. reflexivity. Qed.
Lemma szw_add_r : forall a b, szwrap 32 (a + szwrap 32 b) = szwrap 32 (a + b).
Proof using HMB. intros a b. rewrite (Z.add_comm a), szw_add_l, Z.add_comm. reflexivity. Qed.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A; nf;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite ?szw_add_l, ?szw_add_r; f_equal; f_equal; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Local Ltac ex1 := lazymatch goal with H : msteps _ _ (mkst ?R _ _ _) |- _ => exists R end.
Local Ltac ex2 := lazymatch goal with H : msteps _ _ (mkst ?R _ ?M _) |- _ => exists R, M end.

(* the state cells deflate_stored reads beyond DS6p's accessors *)
Lemma ds6p_pbs : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 24) 8 (ds_pending_buf_size ds).
Proof using . intros mem0 S0 p0 ds0 H. exact (fields_nth DPImg.psegs mem0 S0 _ _ 3 24 8%nat _ H eq_refl eq_refl). Qed.
Lemma ds6p_matches : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 5928) 4 (ds_matches ds).
Proof using . intros mem0 S0 p0 ds0 H. exact (fields_nth DPImg.psegs mem0 S0 _ _ 54 5928 4%nat _ H eq_refl eq_refl). Qed.
Lemma ds6p_bi_valid : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 5940) 4 (ds_bi_valid ds).
Proof using . exact (dsl_bi_valid DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma ds6p_high_water : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 5952) 8 (ds_high_water ds).
Proof using . exact (dsl_high_water DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.
Lemma ds6p_window_size : forall mem S p ds, ds6p_scalars mem S p ds -> cell DPImg.psegs mem (S + 104) 8 (ds_window_size ds).
Proof. exact (dsl_window_size DPImg.psegs AddrP.d_static_l_desc AddrP.d_static_d_desc AddrP.d_static_bl_desc). Qed.

(* ------------------------------------------------------------------ *)
(* +0x104: the loop head: a0 = strm, have = (bi_valid + 42) >> 3; avail_out (lw) <u have ? +0x35c (out) : +0x11c *)
(* ------------------------------------------------------------------ *)

Definition lh_have (X : deflate_state) : Z := (ds_bi_valid X + 42) / 8.
Definition lh_pc (X : deflate_state) : word :=
  if cs_avail_out (ds_strm X) <? lh_have X then ((waddr! (AddrP.f_deflate_stored + 0x37c)) : word)
  else ((waddr! (AddrP.f_deflate_stored + 0x11c)) : word).

Lemma szw_sub : forall a b, szwrap 32 (szwrap 32 a - b) = szwrap 32 (a - b).
Proof using HMB. intros a b. apply szwrap_of_mod; [lia|]. rewrite Zminus_mod, (szwrap_eqm 32 a) by lia. rewrite <- Zminus_mod. reflexivity. Qed.

(* avail_out is loaded with lw (sign-extended) and compared unsigned: for avail_out >= 2^31 the 64-bit value is huge *)
Local Ltac u64_side :=
  try change (2 ^ 3) with 8; rewrite ?szw_sub; repeat (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.FillWinMem.szwrap32_u64 by lia);
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.

Lemma have_rng : forall b, 0 <= b <= 64 -> 5 <= (b + 42) / 8 <= 14.
Proof using HMB. intros b Hb. split; [apply Z.div_le_lower_bound | apply Z.div_le_upper_bound]; lia. Qed.

(* 1.4: ld a0,0(s0) (strm); lw a2,12(s7) (bi_valid); lw a1,32(a0) (avail_out); a2 = have; bltu a1,a2 -> +0x37c *)
Lemma lh_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> 0 <= ds_bi_valid X <= 64 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x104)) : word) m s6p_rom) (mkst R (lh_pc X) m s6p_rom)
    /\ HREGS R /\ getr R 10 = zw strm
    /\ getr R 11 = zw (szwrap 32 (cs_avail_out (ds_strm X))) /\ getr R 12 = zw (lh_have X)
    /\ (forall r : reg, reg_in r [10; 11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG Hbv Hao. open_di HDI. open_hregs HRG.
  pose proof (ds6p_bi_valid _ _ _ _ Hsc) as C5940. pose proof (ds6p_strm _ _ _ _ Hsc) as C0. rewrite Z.add_0_r in C0.
  pose proof (zsl_avail_out DPImg.psegs _ _ _ _ _ Zs) as C32.
  unfold lh_pc, lh_have. pose proof (have_rng _ Hbv) as Hh8.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) ((ds_bi_valid X + 42) / 8)) as [Hlt|Hge].
  - run 8%nat [true] [RVal (EVar 34); RVal (EVar 35); RVal (EVar 36)] NoPins
      [(34%nat, 2 ^ 63); (35%nat, 65); (36%nat, 2 ^ 32)] [strm; ds_bi_valid X; cs_avail_out (ds_strm X)] X;
      try u64_side.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run 8%nat [false] [RVal (EVar 34); RVal (EVar 35); RVal (EVar 36)] NoPins
      [(34%nat, 2 ^ 63); (35%nat, 65); (36%nat, 2 ^ 32)] [strm; ds_bi_valid X; cs_avail_out (ds_strm X)] X;
      try u64_side.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.


(* ------------------------------------------------------------------ *)
(* +0x11c (1.4): s11 = block_start (lw), s6 = strstart (lw), s5 = left = strstart - block_start (subw), s1 = 0xffff;
   left > 0xfffe ? (+0x14c) : avail_in (lw) <u 0xffff - left ? (+0x178: s1 = left + avail_in) : (+0x13c);
   a1 = have' = avail_out - have (subw); len (s1) <u have' ? +0x184 (len kept) : +0x154 (len := have') *)
(* ------------------------------------------------------------------ *)

Definition b2_l (X : deflate_state) : Z := ds_strstart X - ds_block_start X.
Definition b2_hv (X : deflate_state) : Z := cs_avail_out (ds_strm X) - lh_have X.
(* zlib 1.4: len = MAX_STORED; if (left < len && avail_in < len - left) len = left + avail_in *)
Definition b2_l0 (X : deflate_state) : Z :=
  if (b2_l X <? 65535) && (cs_avail_in (ds_strm X) <? 65535 - b2_l X) then b2_l X + cs_avail_in (ds_strm X) else 65535.
Definition b2a_pc (X : deflate_state) : word :=
  if b2_l0 X <? b2_hv X then ((waddr! (AddrP.f_deflate_stored + 0x184)) : word)
  else ((waddr! (AddrP.f_deflate_stored + 0x154)) : word).

Lemma b2a_blk : forall regs m1 m X,
  DI m1 m X -> HREGS regs -> getr regs 10 = zw strm -> getr regs 11 = zw (szwrap 32 (cs_avail_out (ds_strm X))) ->
  getr regs 12 = zw (lh_have X) ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  lh_have X <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= lh_have X < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x11c)) : word) m s6p_rom) (mkst R (b2a_pc X) m s6p_rom)
    /\ HREGS R /\ getr R 10 = zw strm /\ getr R 12 = zw (lh_have X)
    /\ getr R 9 = zw (b2_l0 X) /\ getr R 11 = zw (szwrap 32 (b2_hv X))
    /\ getr R 21 = zw (b2_l X) /\ getr R 27 = zw (ds_block_start X) /\ getr R 22 = zw (ds_strstart X)
    /\ (forall r : reg, reg_in r [9; 11; 13; 14; 21; 22; 27]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X HDI HRG P10 P11 P12 Hbs Hss Hai Hao Hhv. open_di HDI. open_hregs HRG.
  pose proof (ds6p_block_start _ _ _ _ Hsc) as C152. pose proof (ds6p_strstart _ _ _ _ Hsc) as C172.
  pose proof (cell_low4 _ _ _ _ C152 ltac:(lia) ltac:(lia)) as C152l. clear C152.
  pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
  unfold b2a_pc, b2_l0, b2_hv, b2_l in *.
  Local Ltac b2a_run dirs X :=
    run 20%nat dirs [RVal (EVar 37); RVal (EVar 38); RVal (EVar 39)]
      [(10, EVar 34%nat); (11, EVar 35%nat); (12, EVar 36%nat)]
      [(34%nat, 2 ^ 63); (36%nat, 2 ^ 31); (37%nat, 2 ^ 31); (38%nat, 2 ^ 31); (39%nat, 2 ^ 32)]
      [p_strm p; szwrap 32 (cs_avail_out (ds_strm X)); lh_have X; ds_block_start X; ds_strstart X; cs_avail_in (ds_strm X)] X;
    try u64_side.
  rewrite <- (szw_sub (cs_avail_out (ds_strm X)) (lh_have X)).
  Local Ltac b2a_fin HRG Hms HR Hfr :=
    ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr.
  set (l := ds_strstart X - ds_block_start X) in *. set (ai := cs_avail_in (ds_strm X)) in *.
  set (hv := cs_avail_out (ds_strm X) - lh_have X) in *.
  destruct (Z.ltb_spec l 65535) as [T1|T1]; cbn [andb].
  - destruct (Z.ltb_spec ai (65535 - l)) as [T2|T2]; cbn [andb].
    + destruct (Z.ltb_spec (l + ai) hv) as [T3|T3].
      * b2a_run [false; true; false] X. b2a_fin HRG Hms HR Hfr.
      * b2a_run [false; true; true] X. b2a_fin HRG Hms HR Hfr.
    + destruct (Z.ltb_spec 65535 hv) as [T3|T3].
      * b2a_run [false; false; true] X. b2a_fin HRG Hms HR Hfr.
      * b2a_run [false; false; false] X. b2a_fin HRG Hms HR Hfr.
  - destruct (Z.ltb_spec 65535 hv) as [T3|T3].
    + b2a_run [true; true] X. b2a_fin HRG Hms HR Hfr.
    + b2a_run [true; false] X. b2a_fin HRG Hms HR Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x154 (s1 := a1 = have', len = have') / +0x184 (len in s1): len <u left ? +0x188 (all := 0) : +0x15c (all) *)
(* ------------------------------------------------------------------ *)

Definition b2c_pc (len l : Z) : word :=
  if len <? l then ((waddr! (AddrP.f_deflate_stored + 0x188)) : word) else ((waddr! (AddrP.f_deflate_stored + 0x15c)) : word).

Lemma b2c_154 : forall regs m1 m X len l,
  DI m1 m X -> HREGS regs -> getr regs 11 = zw len -> getr regs 21 = zw l -> 0 <= len < 2 ^ 31 -> 0 <= l < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x154)) : word) m s6p_rom) (mkst R (b2c_pc len l) m s6p_rom)
    /\ HREGS R /\ getr R 9 = zw len /\ (forall r : reg, reg_in r [9]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len l HDI HRG P11 P21 Hl Hl'. open_di HDI. open_hregs HRG.
  unfold b2c_pc. destruct (Z.ltb_spec len l) as [T|T].
  - run 4%nat [true] (@nil (option expr)) [(11, EVar 34%nat); (21, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] [len; l] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run 4%nat [false] (@nil (option expr)) [(11, EVar 34%nat); (21, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] [len; l] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma b2c_184 : forall regs m1 m X len l,
  DI m1 m X -> HREGS regs -> getr regs 9 = zw len -> getr regs 21 = zw l -> 0 <= len < 2 ^ 31 -> 0 <= l < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x184)) : word) m s6p_rom) (mkst R (b2c_pc len l) m s6p_rom)
    /\ HREGS R /\ getr R 9 = zw len /\ (forall r : reg, reg_in r []%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X len l HDI HRG P9 P21 Hl Hl'. open_di HDI. open_hregs HRG.
  unfold b2c_pc. destruct (Z.ltb_spec len l) as [T|T].
  - run 4%nat [false] (@nil (option expr)) [(9, EVar 34%nat); (21, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] [len; l] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run 4%nat [true] (@nil (option expr)) [(9, EVar 34%nat); (21, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2 ^ 31)] [len; l] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x15c: all = (len - left == avail_in) (subw, lw, xor, seqz) in a1 / +0x188: all = 0 in a1; then a2 = min_block
   (SP+40): len >=u min_block ? +0x1b0 (the block) : +0x194 (the break test) *)
(* ------------------------------------------------------------------ *)

(* zlib 1.4's all (       's D6U b2_all) *)
Definition b2_all (len l ai : Z) : bool := (l <=? len) && (len - l =? ai).

(* the 64-bit compare of len (>= 0) with a sign-extended 32-bit value *)
Lemma sx_mod_ne : forall len sx, 0 <= len < 2 ^ 31 -> - 2 ^ 31 <= sx < 2 ^ 31 -> len <> sx -> len <> sx mod 2 ^ 64.
Proof using HMB.
  intros len sx Hl Hs E. destruct (Z.leb_spec 0 sx) as [P|P].
  - rewrite Z.mod_small by lia. exact E.
  - rewrite <- (Z.mod_unique sx (2 ^ 64) (-1) (sx + 2 ^ 64)) by lia. lia.
Qed.

(* seqz (xor (subw d) (lw a)): the 32-bit values agree iff d = a (       's D6U all_bit) *)
Lemma all_bit : forall d a, 0 <= d < 2 ^ 31 -> 0 <= a < 2 ^ 32 ->
  (if Z.lxor (szwrap 32 d) (szwrap 32 a) mod 2 ^ 64 <? 1 then 1 else 0) = (if d =? a then 1 else 0).
Proof using HMB.
  intros d a Hd Ha. rewrite (szwrap_small 32 d) by lia.
  assert (Hsx : - 2 ^ 31 <= szwrap 32 a < 2 ^ 31).
  { unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31). pose proof (Z.mod_pos_bound (a + 2 ^ 31) (2 ^ 32) ltac:(lia)). lia. }
  assert (Eda : (d =? a) = (d =? szwrap 32 a)).
  { destruct (Z.ltb_spec a (2 ^ 31)) as [L|L].
    - rewrite (szwrap_small 32 a) by lia. reflexivity.
    - assert (Neg : szwrap 32 a < 0).
      { unfold szwrap. change (2 ^ (32 - 1)) with (2 ^ 31).
        rewrite <- (Z.mod_add (a + 2 ^ 31) (-1) (2 ^ 32)) by lia. rewrite Z.mod_small by lia. lia. }
      destruct (Z.eqb_spec d a); destruct (Z.eqb_spec d (szwrap 32 a)); lia. }
  rewrite Eda. set (sx := szwrap 32 a) in *.
  rewrite (lxor_mod_pow2 d sx) by lia. rewrite (Z.mod_small d (2 ^ 64)) by lia.
  pose proof (Z.mod_pos_bound sx (2 ^ 64) ltac:(lia)) as Hsm.
  assert (Hnn : 0 <= Z.lxor d (sx mod 2 ^ 64)) by (apply Z.lxor_nonneg; split; intros; lia).
  destruct (Z.ltb_spec (Z.lxor d (sx mod 2 ^ 64)) 1) as [T|T].
  - assert (E0 : Z.lxor d (sx mod 2 ^ 64) = 0) by lia. apply (proj1 (Z.lxor_eq_0_iff _ _)) in E0.
    destruct (Z.eqb_spec d sx) as [E|E]; [reflexivity | exfalso; exact (sx_mod_ne d sx Hd Hsx E E0)].
  - destruct (Z.eqb_spec d sx) as [E|E]; [| reflexivity].
    exfalso. rewrite <- E in T. rewrite (Z.mod_small d (2 ^ 64)) in T by lia. rewrite Z.lxor_nilpotent in T. lia.
Qed.

Definition b2b_pc (len : Z) : word :=
  if len <? MINB then ((waddr! (AddrP.f_deflate_stored + 0x194)) : word) else ((waddr! (AddrP.f_deflate_stored + 0x1b0)) : word).

Lemma b2b_15c : forall regs m1 m X ln len l,
  DI m1 m X -> FRM ln m1 -> HREGS regs -> getr regs 10 = zw strm -> getr regs 9 = zw len -> getr regs 21 = zw l ->
  0 <= l <= len -> len < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x15c)) : word) m s6p_rom) (mkst R (b2b_pc len) m s6p_rom)
    /\ HREGS R /\ getr R 9 = zw len
    /\ getr R 11 = zw (if b2_all len l (cs_avail_in (ds_strm X)) then 1 else 0)
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln len l HDI HFR HRG P10 P9 P21 Hl Hlen Hai. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  pose proof (zsl_avail_in DPImg.psegs _ _ _ _ _ Zs) as C8.
  unfold b2b_pc, b2_all. rewrite (proj2 (Z.leb_le l len) (proj2 Hl)). cbn [andb].
  rewrite <- (all_bit (len - l) (cs_avail_in (ds_strm X))) by lia.
  destruct (Z.ltb_spec len MINB) as [T|T].
  - run 8%nat [false] [RVal (EVar 37); RVal (EVar 38)] [(10, EVar 34%nat); (9, EVar 35%nat); (21, EVar 36%nat)]
      [(34%nat, 2 ^ 63); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 32769)]
      [p_strm p; len; l; cs_avail_in (ds_strm X); MINB] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run 8%nat [true] [RVal (EVar 37); RVal (EVar 38)] [(10, EVar 34%nat); (9, EVar 35%nat); (21, EVar 36%nat)]
      [(34%nat, 2 ^ 63); (35%nat, 2 ^ 31); (36%nat, 2 ^ 31); (37%nat, 2 ^ 32); (38%nat, 32769)]
      [p_strm p; len; l; cs_avail_in (ds_strm X); MINB] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

Lemma b2b_188 : forall regs m1 m X ln len l,
  DI m1 m X -> FRM ln m1 -> HREGS regs -> getr regs 9 = zw len -> 0 <= len < l -> l < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x188)) : word) m s6p_rom) (mkst R (b2b_pc len) m s6p_rom)
    /\ HREGS R /\ getr R 9 = zw len
    /\ getr R 11 = zw (if b2_all len l (cs_avail_in (ds_strm X)) then 1 else 0)
    /\ (forall r : reg, reg_in r [11; 12]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln len l HDI HFR HRG P9 Hl Hl'. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  unfold b2b_pc, b2_all. rewrite (proj2 (Z.leb_gt l len) ltac:(lia)). cbn [andb].
  destruct (Z.ltb_spec len MINB) as [T|T].
  - run 6%nat [false] [RVal (EVar 35)] [(9, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 32769)] [len; MINB] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
  - run 6%nat [true] [RVal (EVar 35)] [(9, EVar 34%nat)] [(34%nat, 2 ^ 31); (35%nat, 32769)] [len; MINB] X.
    ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|]. repeat (split; [reg1 HR Hfr|]). fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x194: the break test (len < min_block here): a2 = (flush <> 0) (SP+32) & ((flush == 4) (SP+48) | len <> 0) & all;
   beqz a2 -> +0x3a0 (out), else +0x1b0 *)
(* ------------------------------------------------------------------ *)

Definition b2d_brk (len : Z) (all : bool) : bool := (flush =? 0) || ((len =? 0) && negb (flush =? 4)) || negb all.
Definition b2d_pc (len : Z) (all : bool) : word :=
  if b2d_brk len all then ((waddr! (AddrP.f_deflate_stored + 0x3a0)) : word) else ((waddr! (AddrP.f_deflate_stored + 0x1b0)) : word).

Lemma b2d_194 : forall regs m1 m X ln len (all : bool),
  DI m1 m X -> FRM ln m1 -> HREGS regs -> getr regs 9 = zw len -> getr regs 11 = zw (if all then 1 else 0) ->
  0 <= len < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x194)) : word) m s6p_rom) (mkst R (b2d_pc len all) m s6p_rom)
    /\ HREGS R /\ getr R 9 = zw len /\ getr R 11 = zw (if all then 1 else 0)
    /\ (forall r : reg, reg_in r [12; 13]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln len all HDI HFR HRG P9 P11 Hl. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  unfold b2d_pc.
  (* the all bit's value is read off P11 (all is destructed below) *)
  Local Ltac b2d_run dir X len P11 Eb :=
    lazymatch type of P11 with getr _ _ = zw ?v =>
      run 10%nat [dir] [RVal (EVar 36); RVal (EVar 37)] [(9, EVar 34%nat); (11, EVar 35%nat)]
        [(34%nat, 2 ^ 31); (35%nat, 2); (36%nat, 2); (37%nat, 2)] [len; v; F4; NZF] X end;
    try solve [ revert Eb; unfold b2d_brk; destruct (Z.eqb_spec flush 0); destruct (Z.eqb_spec flush 4);
                destruct (Z.ltb_spec 0 len); destruct (Z.eqb_spec len 0); cbn; intros; first [reflexivity | discriminate | lia] ].
  destruct all; destruct (b2d_brk len _) eqn:Eb.
  - b2d_run true X len P11 Eb.
    all: ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr.
  - b2d_run false X len P11 Eb.
    all: ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr.
  - b2d_run true X len P11 Eb.
    all: ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr.
  - b2d_run false X len P11 Eb.
    all: ex1; split; [exact Hms|]; split; [hregs_via HRG Hfr|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr.
Qed.

(* ------------------------------------------------------------------ *)
(* +0x1b0: last = (flush == Z_FINISH) (SP+48) & all in s2, _tr_stored_block(s, 0, 0, last), ra = +0x1cc *)
(* ------------------------------------------------------------------ *)

Definition b2_last (all : bool) : Z := if (flush =? 4) && all then 1 else 0.

Lemma land_f4_all : forall all : bool, Z.land F4 (if all then 1 else 0) = b2_last all.
Proof using . intros all. unfold b2_last. destruct all, (flush =? 4); reflexivity. Qed.

Lemma b2e_1b0 : forall regs m1 m X ln len (all : bool),
  DI m1 m X -> FRM ln m1 -> HREGS regs -> getr regs 9 = zw len -> getr regs 11 = zw (if all then 1 else 0) ->
  0 <= len < 2 ^ 31 ->
  exists R,
    msteps DPImg.psegs (mkst regs ((waddr! (AddrP.f_deflate_stored + 0x1b0)) : word) m s6p_rom) (mkst R ((waddr! AddrP.f__tr_stored_block) : word) m s6p_rom)
    /\ HREGS R /\ getr R 9 = zw len /\ getr R 18 = zw (b2_last all)
    /\ getr R 10 = zw S /\ getr R 11 = zw 0 /\ getr R 12 = zw 0 /\ getr R 13 = zw (b2_last all)
    /\ getr R 1 = ((waddr! (AddrP.f_deflate_stored + 0x1cc)) : word)
    /\ (forall r : reg, reg_in r [1; 10; 11; 12; 13; 18]%bv = false -> getr R r = getr regs r).
Proof using HL HMB HWF.
  intros regs m1 m X ln len all HDI HFR HRG P9 P11 Hl. open_frm HDI HFR. open_di HDI. open_hregs HRG.
  run 10%nat (@nil bool) [RVal (EVar 36)] [(9, EVar 34%nat); (11, EVar 35%nat)] [(34%nat, 2 ^ 31); (35%nat, 2); (36%nat, 2)]
    [len; if all then 1 else 0; F4] X.
  all: try solve [destruct all; lia].
  ex1. split; [exact Hms|]. split; [hregs_via HRG Hfr|].
  repeat (split; [first [ reg1 HR Hfr
                        | let A := fresh "A" in symex_reg HR (18%bv : reg) as A; rewrite A, land_f4_all; reflexivity
                        | let A := fresh "A" in symex_reg HR (13%bv : reg) as A; rewrite A, land_f4_all; reflexivity ]|]).
  fr_weak Hfr.
Qed.

End Walk.
End FXG.
