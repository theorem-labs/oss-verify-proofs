(*             (            ,    ): FRi's 11-15 image bound in the approved span form `rng RNG AddrA.img_lo
   (AddrA.img_hi - AddrA.img_lo)` (as DStA6a_1's FRi and r2 DeflKitF6a's dkf_open); the zify flag line #[local]
   (class A) *)
(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the loop's trip after the break test, first half (trip_frontA: +0x1a4 -> +0x4f4): the loop head (DStA6a_3.headA), _tr_stored_block(s, 0, 0, last) (DeflCallTsbF6a.call_tsb_gA), the LEN / NLEN bytes (DStA6a_4.l2A) and the inline flush_pending (DStA6a_6.fp1A), with U's SR on the DI base memory (SRA). U: DeflStored6u_3.tc_a. Kit: DStA6a_1's (               ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2 RefDeflStored3 RefDeflStored4 RefDeflStored5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrStoredApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflCallTsbF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_3. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_6.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6A Require Import K34A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_1.
Import DStA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint).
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
Local Abbreviation OLEN0 := (Z.of_nat (length (cs_out_rev (ds_strm ds)))).
Local Abbreviation AV0 := (cs_avail_out (ds_strm ds)).
Local Abbreviation SP := (sp - 320).
Local Abbreviation K := DSTORED_FRAME6a.
Local Abbreviation FR := DSTORED_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - 4480) 4480.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  Z.div_mod_to_equations; lia.
Local Ltac acc_by H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | lia].
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_strm p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRzd); [reflexivity | lia | div_lia0]
      | context [p_pending_buf p] => eapply (rng_acc_litZ _ _ _ _ _ _ FRpd); [reflexivity | lia | div_lia0]
      | _ => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_top : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. lia.
Qed.

Local Ltac side_closer :=
  try solve [ assumption
            | first [ lia
                    | repeat (rewrite (szwrap_small 32) by lia); repeat (rewrite (szwrap_small 64) by lia);
                      rewrite ?Z.mod_small by lia; lia ]
            | change (2 ^ 3) with 8 in *; zcond_close
            | match goal with H : getr ?rs ?r = zw _ |- getr ?rs ?r = zw _ =>
                rewrite H; first [ f_equal; lia
                                 | lazymatch goal with |- zw ?a = zw ?b =>
                                     lazymatch isZcst a with true => lazymatch isZcst b with true =>
                                       apply bv_eq; vm_compute; reflexivity end end end ] end
            | match goal with H : getr ?rs ?r = ?w |- getr ?rs ?r = ?w => exact H end
            | symex_read_auto
            | sh_rd
            | rewrite Z.mod_small by lia; sh_rd
            | symex_sok_auto
            | symex_store_auto
            | intros; first [apply Z.mod_pos_bound; lia | lia]
            | change (2 ^ 3) with 8 in *; Z.div_mod_to_equations; lia
            | symexF_acc ].

Definition dsVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Ltac run_gen pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply reg_in_sub; [| exact Hr]; reflexivity.

Local Ltac reg1 HR Hfr :=
  first [ fr_weak Hfr
        | lazymatch goal with |- getr ?R ?r = _ => rewrite (Hfr r eq_refl); assumption end
        | let A := fresh "A" in
          lazymatch goal with |- getr ?R ?r = _ => symex_reg HR r as A; rewrite A;
            first [ assumption
                  | lazymatch goal with |- ?a = ?a => reflexivity end
                  | f_equal; lia
                  | f_equal; repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
                  | rewrite zw_u; first [assumption | reflexivity]
                  | lazymatch goal with |- zw ?a = _ => lazymatch isZcst a with true => apply bv_eq; vm_compute; reflexivity end end ] end ].

Lemma cell_write_same_eq : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4 by lia; reflexivity
        | rewrite mod8_off by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | lazymatch goal with |- context [ds_pending_buf_size ds - 5 <? ds_w_size ds] =>
            destruct (Z.ltb_spec (ds_pending_buf_size ds - 5) (ds_w_size ds));
            repeat (rewrite (szwrap_small 32) by lia); lia end
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_off : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof.
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0 : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_off; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eq; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eq; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_off; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DSTORED_FRAME6a in H.

Lemma wbytes_localA : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2 : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  unfold DSTORED_FR6a, DSTORED_FRAME6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DSTORED_FR6a; lia | lia]|].
  split; [| exact HS3]. unfold RZ.
  split; [apartF 0%nat 2%nat A; apply cells_write_other; try lia; exact Cw|].
  split; [apartF 0%nat 3%nat A; apply cells_write_other; try lia; exact Cp|].
  split; [apartF 0%nat 4%nat A; apply cells_write_other; try lia; exact Ch|].
  split; [apartF 0%nat 6%nat A; apply zsl_scalars_frame; unfold zsl_SIZE; try lia; exact Zs|].
  split; [apartF 0%nat 8%nat A; unfold zsl_input in *; rewrite Ein in *; apply cells_write_other; try lia; exact Zi|].
  split; [apartF 0%nat 7%nat A; unfold zsl_outA6a in *; apply cells_write_other; try lia; exact Zo|].
  split; [| exact HC].
  unfold RZmisc.
  split; [apply (trees_rod_clear_wr R6a _ _ HRC); (apply wr_ok_wbytes; [apply wr_ok_refl | intros x Hx; apply MF; lia | lia | lia])|].
  split.
  { refine (rom_agree6a ROM [(a, Z.of_nat (length bs))] m _ HRL HRD _ _).
    - apply agree_out_wbytes; try lia; [apply agree_out_refl | apply sub_franges_here; lia].
    - intros x Hx. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x). unfold ZRF. cbn [in_franges]. lia. }
  split; [intros x Hx; apply wbytes_localA; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
  intros x Hx. apply wbytes_grows. exact (HGR x Hx).
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_top2 mb M1 X a bs H1 ltac:(unfold DSTORED_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_top M1 a bs H1' ltac:(unfold DSTORED_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

Local Abbreviation FRMSA := (DStA6a_1.FRMSA sp).
Local Abbreviation SPLA := (DStA6a_1.SPLA S ds flush sp).
Local Abbreviation HREGSA := (DStA6a_1.HREGSA S flush sp).

(* the facts a run reads: DI and AF on the run's memory, the frame's spills, the loop's registers *)
Local Ltac open_m HDI HAF HSPL HRG :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Ews := fresh "Ews" in let Ehs := fresh "Ehs" in let Elbs := fresh "Elbs" in
  destruct HS3 as (Ews & Ehs & Elbs);
  let Hsc := fresh "Hsc" in let MS := fresh "MS" in let MP := fresh "MP" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _ & _ & _ & _ & MS & MP & _); unfold mapped, ds6_SIZE, dsl_SIZE in MS, MP;
  let Zs := fresh "Zs" in let HC := fresh "HC" in let MF := fresh "MF" in let HGRm := fresh "HGRm" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & (_ & _ & _ & MF & HGRm) & HC); unfold mapped in MF;
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DSTORED_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L40 & L48 & L16 & L24 & L32 & L72 & L64 & L104 & L152 & L176 & L96 & L160 & L8 & L184
                      & L120 & L112 & L0 & L208 & L80 & L128 & L144 & L88 & L136 & L56);
  unfold cell in *;
  pose proof HRG as (Q27 & Q25 & Q23 & Q9 & Q26 & Q24 & Q20 & Q2);
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  let A01 := fresh "A01" in let A06 := fresh "A06" in let A16 := fresh "A16" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06; apartF 1%nat 6%nat A16.

(* a spill read whose value is a shadow address: its bound goes through the division *)
Local Ltac spill_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : rdn sg m (zw a) n = Some (Z_to_le_bytes n _) |- _ =>
          eapply symex_read_le; [exact H |];
          rewrite Z.mod_small; [reflexivity |];
          repeat match goal with H' : context [_ / 2 ^ 3] |- _ => clear H' end;
          change (2 ^ 3) with 8; Z.div_mod_to_equations; lia
      end
  end.

(* a lw-loaded value compared unsigned: for values >= 2^31 the 64-bit value is huge *)
Local Ltac u64_side :=
  try change (2 ^ 3) with 8 in *; rewrite ?szw_subA; repeat (rewrite OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1.FillWinMem.szwrap32_u64 by lia);
  repeat match goal with |- context [(?a - ?b) mod 2 ^ 32] => rewrite (Z.mod_small (a - b) (2 ^ 32)) by lia end;
  repeat match goal with |- context [?a <? 2 ^ 31] => destruct (Z.ltb_spec a (2 ^ 31)) end; lia.

(* a register-only run's end: the registers it keeps (HREGSA), the values it sets, its frame *)
Local Ltac blk_fin1 :=
  cbn beta iota;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold DStA6a_1.HREGSA; repeat split; reg1 HR Hfr|];
    repeat (split; [first [reg1 HR Hfr | match goal with |- ?g => idtac "REGFAIL" g end; fail] |]);
    first [fr_weak Hfr | match goal with |- ?g => idtac "FRFAIL" g end; fail]
  end.


Hypothesis HPBS : 5 <= ds_pending_buf_size ds < 2 ^ 31.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Local Abbreviation headA := (DStA6a_3.headA ROM mem S p zp ds flush ra sp RNG HA HF HPBS).
Local Abbreviation hstopA := (DStA6a_3.hstopA ds flush).
Local Abbreviation hlastA := (DStA6a_3.hlastA flush).
Local Abbreviation call_tsb := (DeflCallTsbF6a.call_tsb_gA ROM mem S p zp ds flush ra sp K FR RNG HA HF AMEMCPY).
Local Abbreviation l2A := (DStA6a_4.l2A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation fp1A := (DStA6a_6.fp1A ROM mem S p zp ds flush ra sp RNG HA HF TFBITS AMEMCPY).
Local Abbreviation top_agreeA := (DStA6a_6.top_agreeA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation SPLA_top := (DStA6a_4.SPLA_top S ds flush sp).
Local Abbreviation FRMSA_top := (DStA6a_4.FRMSA_top sp).

(* U's SR: the DI base memory agrees with the entry memory outside the lz footprint (with the output so far) *)
Definition SRA (m1 : word -> option byte) (X : deflate_state) : Prop :=
  agree_out (ZRFo K S sp p zp ds (Z.of_nat (length (cs_out_rev (ds_strm X))))) mem m1.

Lemma SRA_mono : forall m1 X X', SRA m1 X ->
  Z.of_nat (length (cs_out_rev (ds_strm X))) <= Z.of_nat (length (cs_out_rev (ds_strm X'))) -> SRA m1 X'.
Proof.
  intros m1 X X' H Hl. unfold SRA in *. eapply agree_out_weaken; [exact H|].
  unfold ZRFo. cbn [in_franges]. intros x Hx. lia.
Qed.

Lemma SRA_frame : forall m1 m1' X, SRA m1 X -> agree_out [(SP, 320)] m1 m1' -> SRA m1' X.
Proof.
  intros m1 m1' X H Hag. unfold SRA in *. apply (agree_out_trans _ mem m1 m1'); [exact H|].
  eapply agree_out_weaken; [exact Hag|]. unfold ZRFo, DSTORED_FRAME6a. cbn [in_franges]. intros x [Hx|[]]. lia.
Qed.

(* the model's trip pieces keep block_start / strstart; flush_pending only grows the output *)
Lemma keeps_bsA : keeps ds_block_start true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.
Lemma keeps_ssA : keeps ds_strstart true true.
Proof.
  constructor; intros; try match goal with tt : tree_id |- _ => destruct tt end;
    match goal with ss : deflate_state |- _ => destruct ss; reflexivity end.
Qed.
Lemma tsb_bsA : forall s buf len last, ds_block_start (tr_stored_block s buf len last) = ds_block_start s.
Proof. intros. exact (k_tr_stored_block ds_block_start true true keeps_bsA eq_refl s buf len last). Qed.
Lemma tsb_ssA : forall s buf len last, ds_strstart (tr_stored_block s buf len last) = ds_strstart s.
Proof. intros. exact (k_tr_stored_block ds_strstart true true keeps_ssA eq_refl s buf len last). Qed.

Lemma tfb_bs_ss : forall s, ds_block_start (tr_flush_bits s) = ds_block_start s /\ ds_strstart (tr_flush_bits s) = ds_strstart s.
Proof.
  intros s. destruct (DeflSlow6_1_free.tr_flush_bits_cases s) as [E|[E|E]]; rewrite E; [split; reflexivity| |];
    unfold put_byte; dsred; split; reflexivity.
Qed.

Lemma fp_bs_ss : forall s, ds_block_start (flush_pending s) = ds_block_start s /\ ds_strstart (flush_pending s) = ds_strstart s.
Proof.
  intros s. rewrite DeflM.flush_pending_eq. cbv zeta. destruct (tfb_bs_ss s) as (E1 & E2).
  destruct (fp_len (tr_flush_bits s) =? 0); [split; assumption|].
  unfold fp_tail. cbv zeta. destruct (_ =? 0); dsred; split; assumption.
Qed.

Lemma emit_lenA : forall st l, length (cs_out_rev (cs_emit st l)) = (length l + length (cs_out_rev st))%nat.
Proof. intros st l. unfold cs_emit. cbn. rewrite List.rev_append_rev, length_app, length_rev. reflexivity. Qed.

Lemma fp_out_monoA : forall s, (length (cs_out_rev (ds_strm s)) <= length (cs_out_rev (ds_strm (flush_pending s))))%nat.
Proof.
  intros s. unfold flush_pending. cbv zeta.
  assert (E : ds_strm (tr_flush_bits s) = ds_strm s)
    by (pose proof (DeflSlow6_1_free.tr_flush_bits_nobits s) as N; unfold DeflSlow6_1_free.ds_nobits in N; congruence).
  destruct (_ =? 0); [rewrite E; lia|].
  destruct (_ =? 0); dsred; cbn [cs_out_rev cset_avail_out cset_total_out]; rewrite emit_lenA, E; lia.
Qed.

Lemma hdr4_strmA : forall s len, ds_strm (hdr4 s len) = ds_strm s.
Proof. intros s len. unfold hdr4. cbn [ds_strm set_pending_buf]. reflexivity. Qed.
Lemma hdr4_bs_ss : forall s len, ds_block_start (hdr4 s len) = ds_block_start s /\ ds_strstart (hdr4 s len) = ds_strstart s.
Proof. intros s len. unfold hdr4. cbv zeta. dsred. split; reflexivity. Qed.
Lemma hdr4_pendingA : forall s len, ds_pending (hdr4 s len) = ds_pending s.
Proof. intros s len. unfold hdr4. cbv zeta. dsred. reflexivity. Qed.

Lemma hlastA_range : forall X, 0 <= hlastA X <= 1.
Proof. intros X. rewrite DStA6a_3.hlastA_14. unfold DStA6a_3.head14_last, DStA6a_3.lastA. destruct (_ && _); lia. Qed.

Local Abbreviation SPLA_topX := (DStA6a_4.SPLA_topX S ds flush sp).
Local Abbreviation FRMSA_topX := (DStA6a_4.FRMSA_topX sp).

(** * The trip's first half: +0x18c -> +0x4fc, when the head does not stop (zlib 1.4, mmap-port           ): the head
    stores nothing; _tr_stored_block returns to +0x2c4; the LEN / NLEN bytes spill len at SP + 192; the inline
    flush_pending spills left at SP + 168 and last at SP + 200 and leaves block_start / strstart in s7 / s2 (FPK) *)
Theorem trip_frontA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> SPLA m -> FRMSA m regs0 -> HREGSA regs -> SRA m1 X ->
  0 <= ds_bi_valid X <= 16 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 ->
  0 <= ds_block_start X <= ds_strstart X -> ds_strstart X < 2 ^ 31 -> hstopA X = false ->
  BINV PBL X -> 4 <= ds_pending (tr_stored_block X None 0 (hlastA X)) <= PBL ->
  DStA6a_6.fp1_pre ds (hdr4 (tr_stored_block X None 0 (hlastA X)) (slen X)) ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x18c)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0x4fc)) : word) M s6a_rom)
    /\ DI m1' M (flush_pending (hdr4 (tr_stored_block X None 0 (hlastA X)) (slen X)))
    /\ AF M /\ SPLA M /\ FRMSA M regs0 /\ cell s6a_segs M (SP + 200) 8 (hlastA X)
    /\ cell s6a_segs M (SP + 168) 8 (sleft X) /\ cell s6a_segs M (SP + 192) 8 (slen X)
    /\ DStA6a_5.FPK S p sp R (ds_block_start X) (ds_strstart X) /\ getr R 9 = zw (S + 96)
    /\ SRA m1' (flush_pending (hdr4 (tr_stored_block X None 0 (hlastA X)) (slen X))) /\ K34A regs R.
Proof.
  intros regs regs0 m1 m X HDI HAF HSPL HFRM HRG HSR Hbv Hao Hai Hbs Hss Hst HBI Hroom Hfp.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK. pose proof (wf_lbs _ HWF) as Wlbs.
  unfold HIGHMEM_LO, DSTORED_FRAME6a, DSTORED_FR6a in *.
  assert (Hsl : 0 <= sleft X) by (unfold sleft; lia).
  pose proof (hdrb_range X Hbv) as Hh.
  assert (Hgo : hdrb X <= cs_avail_out (ds_strm X)).
  { unfold DStA6a_3.hstopA in Hst. apply Bool.orb_false_elim in Hst. destruct Hst as [Hst _]. apply Z.ltb_ge in Hst. lia. }
  pose proof (slen_range X Hsl ltac:(lia) Hgo) as (Rs0 & _).
  pose proof (sL1_range X Hsl ltac:(lia)) as (Rs1 & _).
  assert (Hsln : 0 <= slen X < 65536) by (unfold MAX_STORED in Rs1; lia).
  pose proof (hlastA_range X) as Hlast.
  (* the loop head, to the _tr_stored_block call; no store *)
  destruct (headA regs m1 m X HDI HAF HSPL HRG Hbv Hao Hai Hbs Hss)
    as (R1 & Hms1 & HRG1 & _ & Hgo1 & Hfr1).
  unfold DStA6a_3.head_pc in Hms1. rewrite Hst in Hms1.
  destruct (Hgo1 Hst) as (A8 & A10 & A11 & A12 & A13 & A1 & A18 & A19 & A21 & A22).
  pose proof HRG1 as (Q27 & Q25 & Q23 & Q9 & Q26 & Q24 & Q20 & Q2).
  (* _tr_stored_block(s, 0, 0, last), ret +0x2c4 *)
  destruct (call_tsb R1 m1 m X ((waddr! (AddrA.f_deflate_stored + 0x2c4)) : word) SP None 0 0 (hlastA X)
              HDI HAF ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia) Hlast ltac:(lia) (conj eq_refl eq_refl)
              ltac:(unfold SB_FRAME6a, AM_STK, DSTORED_FRAME6a, DSTORED_FR6a; lia) A10 A11 A12 A13 Q2 A1)
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hfr2 & Hag2).
  assert (T2 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M2 a w v).
  { apply (top_agreeA _ _ _ Hag2). apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05.
    unfold DeflCallTsbF6a.Ftsb, SB_FRAME6a, AM_STK, ds6_SIZE, dsl_SIZE in *.
    intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; lia. }
  assert (HSPL2 : SPLA M2) by exact (SPLA_top m M2 HSPL T2).
  assert (HFRM2 : FRMSA M2 regs0) by exact (FRMSA_top m M2 regs0 HFRM T2).
  assert (HRG2 : HREGSA R2).
  { unfold DStA6a_1.HREGSA. rewrite !Hfr2 by reflexivity. repeat split; assumption. }
  set (Y1 := tr_stored_block X None 0 (hlastA X)) in *.
  (* the LEN / NLEN bytes; len spilled at SP + 192 *)
  destruct (l2A R2 m1 M2 Y1 (slen X) HDI2 HAF2 HSPL2 HRG2
              ltac:(rewrite (Hfr2 18%bv eq_refl); exact A18) Hsln ltac:(lia))
    as (R3 & M3 & m1a & Hms3 & HDI3 & HAF3 & TOP3 & C192 & Hag3 & HRG3 & Hfr3).
  assert (HSPL3 : SPLA M3) by exact (SPLA_topX M2 M3 HSPL2 TOP3).
  assert (HFRM3 : FRMSA M3 regs0) by exact (FRMSA_topX M2 M3 regs0 HFRM2 TOP3).
  set (Y2 := hdr4 Y1 (slen X)) in *.
  assert (Ebs : ds_block_start Y2 = ds_block_start X).
  { subst Y2 Y1. destruct (hdr4_bs_ss (tr_stored_block X None 0 (hlastA X)) (slen X)) as (E1 & _).
    rewrite E1. apply tsb_bsA. }
  assert (Ess : ds_strstart Y2 = ds_strstart X).
  { subst Y2 Y1. destruct (hdr4_bs_ss (tr_stored_block X None 0 (hlastA X)) (slen X)) as (_ & E2).
    rewrite E2. apply tsb_ssA. }
  (* the inline flush_pending; left at SP + 168, last at SP + 200 *)
  destruct (fp1A R3 regs0 m1a M3 Y2 (slen X) (sleft X) (hlastA X) HDI3 HAF3 HSPL3 HFRM3 C192 HRG3
              ltac:(rewrite (Hfr3 8%bv eq_refl), (Hfr2 8%bv eq_refl); exact A8)
              ltac:(rewrite (Hfr3 18%bv eq_refl), (Hfr2 18%bv eq_refl); exact A18)
              ltac:(rewrite (Hfr3 19%bv eq_refl), (Hfr2 19%bv eq_refl); exact A19)
              ltac:(rewrite (Hfr3 21%bv eq_refl), (Hfr2 21%bv eq_refl), Ess; exact A21)
              ltac:(rewrite (Hfr3 22%bv eq_refl), (Hfr2 22%bv eq_refl), Ebs; exact A22)
              Hlast Hsln ltac:(unfold sleft in *; lia) ltac:(rewrite Ebs, Ess; lia) ltac:(rewrite Ess; lia) Hfp)
    as (R4 & M4 & m1b & Hms4 & HDI4 & HAF4 & HSPL4 & HFRM4 & C192b & C168b & C200b & Hag4 & FK4 & B9 & K4).
  rewrite Ebs, Ess in FK4.
  exists R4, M4, m1b. split.
  { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
    eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
  split; [exact HDI4|]. split; [exact HAF4|]. split; [exact HSPL4|]. split; [exact HFRM4|]. split; [exact C200b|].
  split; [exact C168b|]. split; [exact C192b|]. split; [exact FK4|]. split; [exact B9|].
  split; [| k34A_chain].
  apply (SRA_mono m1b X); [exact (SRA_frame m1a m1b X (SRA_frame m1 m1a X HSR Hag3) Hag4)|].
  pose proof (fp_out_monoA Y2) as F. subst Y2 Y1. rewrite hdr4_strmA, DeflCallTsbF6a.tsbg_strmA in F. lia.
Qed.

End Walk.
End FXG.
