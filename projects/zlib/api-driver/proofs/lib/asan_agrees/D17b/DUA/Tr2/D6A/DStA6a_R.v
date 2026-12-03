(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the mid part's read: from +0xdac (s4 = have) to the fin +0xf8c against U's MRD: have = min(have, avail_in); have == 0 (DStA6a_O.m6zA); else avail_in -= have and __asan_memcpy(window + strstart, next_in, have) (m6nA, DeflStWinF6a.call_amciw6aF), the checksum by wrap (DStA6a_P.m3A, DStA6a_Q.call_adlW / call_crcW, m4A / m5A) and the tail (m7A: next_in, total_in, strstart, insert). U: DeflStored6u_A.mid_read_run. Kit: DStA6a_1's (               ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2 RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA StackA LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a DS6a DKBase6a TreesRod6a TreesApi6a TrApi6a DeflBlkApi6a DeflKit6a ShadowE1 ShadowSym Callee6a CalleeF6a CalleeFk6a DeflKitA6a TrSmallApiF6a DeflKitF6a.
Import ListNotations.
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2 RefDeflStored3 ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require CkStmtF6a DeflStWinF6a DStA6a_4 DStA6a_6 DStA6a_A DStA6a_L DStA6a_O DStA6a_P DStA6a_Q.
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


Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Hypothesis ADLERF : CkStmtF6a.adler32_run6aF.
Hypothesis CRCF : CkStmtF6a.crc32_run6aF.
Hypothesis HTABF : CkStmtF6a.ck_tabs_rngF RNG.
Local Abbreviation call_amciw := (DeflStWinF6a.call_amciw6aF ROM mem S p zp ds flush ra sp K FR RNG HA HF AMEMCPY).
Local Abbreviation DI_st_win_f := (DeflStWinF6a.DI_st_win_f ROM mem S p zp ds flush ra sp K FR HA).
Local Abbreviation win_postA := (DStA6a_L.win_postA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation AF_wbytes_S := (DStA6a_L.AF_wbytes_S ROM mem S p zp ds flush ra sp HA).
Local Abbreviation TOPA_wbytes_S := (DStA6a_L.TOPA_wbytes_S ROM mem S p zp ds flush ra sp HA).
Local Abbreviation AF_strm_agree := (DStA6a_A.AF_strm_agree ROM mem S p zp ds flush ra sp HA).
Local Abbreviation top_strm := (DStA6a_A.top_strm ROM mem S p zp ds flush ra sp HA).
Local Abbreviation top_agreeA := (DStA6a_6.top_agreeA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation SPLA_top := (DStA6a_4.SPLA_top S ds flush sp).
Local Abbreviation FRMSA_top := (DStA6a_4.FRMSA_top sp).
Local Abbreviation DI_eqst := (DeflKit6a.DI_eqst ROM mem S p zp ds sp K FR).
Local Abbreviation m6zA := (DStA6a_O.m6zA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation m6nA := (DStA6a_O.m6nA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation m3A := (DStA6a_P.m3A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation m4A := (DStA6a_P.m4A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation m5A := (DStA6a_P.m5A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation m7A := (DStA6a_P.m7A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation call_adlW := (DStA6a_Q.call_adlW ROM mem S p zp ds flush ra sp RNG HA HF ADLERF).
Local Abbreviation call_crcW := (DStA6a_Q.call_crcW ROM mem S p zp ds flush ra sp RNG HA HF CRCF HTABF).
Local Abbreviation m6_have := DStA6a_O.m6_have.

Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

Local Ltac strm_agree :=
  repeat (apply agree_out_wbytes;
          [ | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia ]);
  apply agree_out_refl.

(** * the model's read into the window (U's MRD, read_buf_win_eq) *)
Definition MRDA (s : deflate_state) (have : Z) : deflate_state :=
  if negb (Z.eqb have 0) then
    let '(s, _) := read_buf s (RB_window (ds_strstart s)) have in
    let s := set_strstart s (ds_strstart s + have) in
    set_insert s (ds_insert s + MIN have (wrap32 (ds_w_size s - ds_insert s)))
  else s.

Definition rb_nA (X : deflate_state) (size : Z) : Z :=
  if size <? cs_avail_in (ds_strm X) then size else cs_avail_in (ds_strm X).

Lemma read_buf_win_eqA : forall X off size,
  0 <= ds_wrap X <= 2 ->
  read_buf X (RB_window off) size =
  (if rb_nA X size =? 0 then X
   else set_strm (set_window X (arr_upd (ds_window X) off (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) (rb_nA X size))))
          (DStA6a_A.rbx_csA (ds_strm X) (ds_wrap X) (rb_nA X size)),
   rb_nA X size).
Proof.
  intros X off size Hw. unfold read_buf, rb_nA, DStA6a_A.rbx_csA, DStA6a_A.rb_ioA. cbv zeta.
  destruct (Z.ltb_spec size (cs_avail_in (ds_strm X))); destruct (_ =? 0) eqn:E; [rewrite Z.eqb_eq in E; rewrite E; reflexivity | |
    rewrite Z.eqb_eq in E; rewrite E; reflexivity |];
    (destruct (Z.eqb_spec (ds_wrap X) 1) as [W1|W1];
     [ dsred; rewrite W1; reflexivity
     | dsred; destruct (Z.eqb_spec (ds_wrap X) 1); [lia|]; destruct (Z.eqb_spec (ds_wrap X) 2); reflexivity ]).
Qed.

(* the read's facts on the state it reads from (U's RBOK) *)
Definition RBOKA (X : deflate_state) (n : Z) : Prop :=
  0 <= cs_next_in (ds_strm X) /\ cs_next_in (ds_strm X) + n <= arr_len (cs_input (ds_strm X))
  /\ 0 <= ds_wrap X <= 2 /\ (ds_wrap X = 1 -> adler_canon (cs_adler (ds_strm X))) /\ 0 <= cs_adler (ds_strm X) < 2 ^ 64
  (* r2 (                  ,                    ): U's bound 2^64 (was 2^63); the read stores wrap64 (total_in + n) *)
  /\ 0 <= cs_total_in (ds_strm X) < 2 ^ 64
  /\ (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256).

(** * a checksum call's frame below SP: DI, AF and the frame facts across it *)
Lemma ck_postA : forall (FRc : Z) m1 M M' Y regs0, 0 < FRc <= 160 ->
  DI m1 M Y -> AF M -> SPLA M -> FRMSA M regs0 -> agree_out [(SP - FRc, FRc)] M M' -> (forall x, M x <> None -> M' x <> None) ->
  DI m1 M' Y /\ AF M' /\ SPLA M' /\ FRMSA M' regs0.
Proof.
  intros FRc m1 M M' Y regs0 HFc HDI HAF HSPL HFRM Hag HG.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  unfold DSTORED_FRAME6a, DSTORED_FR6a, HIGHMEM_LO in *.
  assert (WINc : forall x, in_franges [(SP - FRc, FRc)] x -> sp - DSTORED_FRAME6a <= x < sp - DSTORED_FR6a)
    by (intros x [Hx|[]]; unfold DSTORED_FRAME6a, DSTORED_FR6a; lia).
  assert (T : DStA6a_4.TOPA sp M M').
  { intros a w v Ha0 Ha1 Hc. apply (top_agreeA _ _ _ Hag); [intros x [Hx|[]]; cbn in Hx; lia | lia | lia | exact Hc]. }
  split.
  { apply (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA m1 M M' Y _ HDI Hag WINc); [| exact HG].
    pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF3 & _) & _) & _).
    unfold mapped, DSTORED_FRAME6a in MF3. intros x [Hin|[]]. apply MF3. lia. }
  split.
  { pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & HC3) & _). pose proof HC3 as (_ & _ & _ & _ & Eo & Ha & _).
    apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA _ (ds_strm Y) M M' HAF Hag); [| lia].
    intros x Hx. specialize (WINc x Hx). unfold DeflKit6a.GDo. cbn [in_franges]. left.
    unfold DSTORED_FRAME6a, DSTORED_FR6a in WINc. lia. }
  split; [exact (SPLA_top M M' HSPL T) | exact (FRMSA_top M M' regs0 HFRM T)].
Qed.

(** * the tail's four stores (DStA6a_P.m7_mem) at the DI level *)
Lemma m7_postA : forall m1 MB Y n regs0,
  DI m1 MB Y -> AF MB -> SPLA MB -> FRMSA MB regs0 ->
  0 < n -> 0 <= cs_next_in (ds_strm Y) -> INP + cs_next_in (ds_strm Y) + n < 2 ^ 63 -> 0 <= cs_total_in (ds_strm Y) < 2 ^ 64 ->
  0 <= ds_strstart Y -> ds_strstart Y + n <= 2 * ws ->
  let Y' := set_strm Y (DStA6a_A.rb_ioA (ds_strm Y) n) in
  DI m1 (DStA6a_P.m7_mem S p zp ds MB Y n)
     (set_insert (set_strstart Y' (ds_strstart Y + n)) (DStA6a_P.m7_ins ds Y n))
  /\ AF (DStA6a_P.m7_mem S p zp ds MB Y n) /\ SPLA (DStA6a_P.m7_mem S p zp ds MB Y n)
  /\ FRMSA (DStA6a_P.m7_mem S p zp ds MB Y n) regs0.
Proof.
  intros m1 MB Y n regs0 HDI HAF HSPL HFRM Hn Hni0 Hni1 Hti Hss0 Hss1 Y'.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HDI as (_ & (_ & _ & _ & Zs & _ & _ & _ & HC) & _). pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  apartF 1%nat 6%nat A16. unfold zsl_SIZE in Hstrm.
  unfold DStA6a_P.m7_mem.
  replace (zw strm) with (zw (strm + 0)) by (f_equal; lia).
  replace (INP + cs_next_in (ds_strm Y) + n) with (INP + (cs_next_in (ds_strm Y) + n)) by lia.
  pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m1 MB Y (cset_next_in (ds_strm Y) (cs_next_in (ds_strm Y) + n)) 0 8%nat
                (INP + (cs_next_in (ds_strm Y) + n)) HDI
                (zsl_upd_next_in s6a_segs MB strm zp S (ds_strm Y) (cs_next_in (ds_strm Y) + n) Zs ltac:(lia)
                   ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI1.
  pose proof HDI1 as (_ & (_ & _ & _ & Zs1 & _) & _).
  rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm Y) + n) (wrap64 (cs_total_in (ds_strm Y) + n)))
    by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
  pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m1 _ _ (DStA6a_A.rb_ioA (ds_strm Y) n) 16 8%nat
                (wrap64 (cs_total_in (ds_strm Y) + n)) HDI1
                (zsl_upd_total_in s6a_segs _ strm zp S _ (wrap64 (cs_total_in (ds_strm Y) + n)) Zs1 ltac:(lia)
                   ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI2.
  rewrite DStA6a_A.ss_ssA in HDI2. fold Y' in HDI2.
  set (M2 := wbytes (wbytes MB (zw (strm + 0)) (Z_to_le_bytes 8 (INP + (cs_next_in (ds_strm Y) + n))))
               (zw (strm + 16)) (Z_to_le_bytes 8 (wrap64 (cs_total_in (ds_strm Y) + n)))) in *.
  assert (AG2 : agree_out [(strm, 112)] MB M2) by (subst M2; strm_agree).
  pose proof (AF_strm_agree MB M2 HAF AG2) as HAF2. pose proof (top_strm MB M2 AG2) as T2.
  split.
  { apply (DeflKit6a.DI_st_insert _ _ _ _ _ _ _ _ _ _ _ HH); [| reflexivity].
    apply (DeflKit6a.DI_st_strstart _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI2 | reflexivity]. }
  assert (T4 : DStA6a_4.TOPA sp M2 (wbytes (wbytes M2 (zw (S + 172)) (Z_to_le_bytes 4 (ds_strstart Y + n)))
                                      (zw (S + 5932)) (Z_to_le_bytes 4 (DStA6a_P.m7_ins ds Y n)))).
  { eapply DStA6a_4.TOPA_trans; [| apply TOPA_wbytes_S; [lia | rewrite length_Z_to_le_bytes; cbn; lia]].
    apply TOPA_wbytes_S; [lia | rewrite length_Z_to_le_bytes; cbn; lia]. }
  assert (T24 : DStA6a_4.TOPA sp MB (wbytes (wbytes M2 (zw (S + 172)) (Z_to_le_bytes 4 (ds_strstart Y + n)))
                                      (zw (S + 5932)) (Z_to_le_bytes 4 (DStA6a_P.m7_ins ds Y n))))
    by (eapply DStA6a_4.TOPA_trans; [exact T2 | exact T4]).
  split.
  { apply AF_wbytes_S; [ | lia | rewrite length_Z_to_le_bytes; cbn; lia].
    apply AF_wbytes_S; [exact HAF2 | lia | rewrite length_Z_to_le_bytes; cbn; lia]. }
  split; [exact (SPLA_top _ _ HSPL T24) | exact (FRMSA_top _ _ regs0 HFRM T24)].
Qed.

Local Abbreviation HREGM := (DStA6a_O.HREGM S sp).

(** * +0xdc0 -> +0xf98: the read into the window, against MRDA X (m6_have X h). zlib 1.4 (mmap-port           ):
    the read leaves s8 = S, s11 = strm, s7 = sh(S) (reloaded at +0xefc after a checksum), and keeps s2 / s5
    (high_water's address, for the fin) *)
Theorem mid_readA : forall regs (regs0 : bvmap 5 word) m1 m X h,
  DI m1 m X -> AF m -> SPLA m -> FRMSA m regs0 -> HREGM regs h ->
  0 <= h < 2 ^ 31 -> 0 <= cs_avail_in (ds_strm X) < 2 ^ 32 -> 0 <= ds_strstart X ->
  ds_strstart X + m6_have X h <= 2 * ws -> 0 <= ds_insert X <= 2 * ws ->
  (m6_have X h <> 0 -> RBOKA X (m6_have X h)) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0xdc0)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0xf98)) : word) M s6a_rom)
    /\ DI m1 M (MRDA X (m6_have X h)) /\ AF M /\ SPLA M /\ FRMSA M regs0
    /\ getr R 24 = zw S /\ getr R 27 = zw strm /\ getr R 25 = zw 2147450880 /\ getr R 2 = zw SP
    /\ getr R 23 = zw (S / 2 ^ 3 + 2147450880) /\ getr R 26 = zw (S + 5928)
    /\ getr R 18 = getr regs 18 /\ getr R 21 = getr regs 21 /\ K34A regs R.
Proof.
  intros regs regs0 m1 m X h HDI HAF HSPL HFRM HRM Hh Hai Hss0 Hss1 Hins HRB.
  pose proof HRM as (Q27 & Q25 & Q23 & Q9 & Q26 & Q2 & P20).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  unfold HIGHMEM_LO, DSTORED_FRAME6a, DSTORED_FR6a in *.
  pose proof HDI as (_ & (_ & _ & _ & Zs & _ & _ & _ & HC) & (Ews & _ & _)). pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  apartF 0%nat 2%nat Ap02. apartF 0%nat 6%nat Ap06. apartF 2%nat 6%nat Ap26. unfold zsl_SIZE in Hstrm.
  assert (Hn : 0 <= m6_have X h <= h /\ m6_have X h <= cs_avail_in (ds_strm X))
    by (unfold DStA6a_O.m6_have; destruct (Z.ltb_spec (cs_avail_in (ds_strm X)) h); lia).
  destruct (Z.eq_dec (m6_have X h) 0) as [Z0|Z0].
  - (* have == 0 *)
    destruct (m6zA regs m1 m X h HDI HAF HSPL HRM Hh Hai Z0) as (R1 & Hms1 & A24 & A27 & Hfr1).
    exists R1, m. split; [exact Hms1|]. split; [unfold MRDA; rewrite Z0; exact HDI|].
    split; [exact HAF|]. split; [exact HSPL|]. split; [exact HFRM|].
    split; [exact A24|]. split; [exact A27|].
    split; [rewrite (Hfr1 25%bv eq_refl); exact Q25|]. split; [rewrite (Hfr1 2%bv eq_refl); exact Q2|].
    split; [rewrite (Hfr1 23%bv eq_refl); exact Q23|]. split; [rewrite (Hfr1 26%bv eq_refl); exact Q26|].
    split; [rewrite (Hfr1 18%bv eq_refl); reflexivity|]. split; [rewrite (Hfr1 21%bv eq_refl); reflexivity | k34A_chain].
  - destruct (HRB Z0) as (Hni & Hnl & Hw & Hcan & Had & Hti & Hib).
    set (n := m6_have X h) in *.
    rewrite Ein in Hnl, Hib.
    destruct (m6nA regs m1 m X h HDI HAF HSPL HRM Hh Hai Z0 ltac:(lia) Hni ltac:(lia))
      as (R1 & Hms1 & A24 & A27 & A9 & A8 & A20 & A22 & A10 & A11 & A12 & A1 & Hfr1).
    fold n in Hms1, A20, A22, A12.
    (* avail_in -= have *)
    set (st1 := cset_avail_in (ds_strm X) (cs_avail_in (ds_strm X) - n)).
    set (M1 := wbytes m (zw (strm + 8)) (Z_to_le_bytes 4 (cs_avail_in (ds_strm X) - n))) in *.
    assert (HDI1 : DI m1 M1 (set_strm X st1)).
    { apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m1 m X st1 8 4%nat _ HDI
               (zsl_upd_avail_in s6a_segs m strm zp S (ds_strm X) _ Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)));
        subst st1; cbn; try reflexivity; lia. }
    assert (AG1 : agree_out [(strm, 112)] m M1) by (subst M1; strm_agree).
    pose proof (AF_strm_agree m M1 HAF AG1) as HAF1. pose proof (top_strm m M1 AG1) as T1.
    pose proof (SPLA_top m M1 HSPL T1) as HSPL1. pose proof (FRMSA_top m M1 regs0 HFRM T1) as HFRM1.
    assert (A2 : getr R1 2 = zw SP) by (rewrite (Hfr1 2%bv eq_refl); exact Q2).
    (* __asan_memcpy(window + strstart, next_in, have) *)
    destruct (call_amciw R1 m1 M1 (set_strm X st1) (ds_strstart X) (cs_next_in (ds_strm X)) (Z.to_nat n)
                ((waddr! (AddrA.f_deflate_stored + 0xe58)) : word) SP
                HDI1 HAF1 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold AM_STK, DSTORED_FRAME6a, DSTORED_FR6a; lia) A1 A2 A10 A11
                ltac:(rewrite A12, Z2Nat.id by lia; reflexivity) ltac:(rewrite Z2Nat.id by lia; lia))
      as (R2 & M2 & Hms2 & Hag2 & C10 & C2 & Hfr2 & HG2).
    set (bs := fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm X)) (Z.to_nat n)) in *.
    set (w' := arr_upd (ds_window X) (ds_strstart X) (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n)).
    assert (LB : Z.of_nat (length bs) = n) by (subst bs; rewrite fbytes_length; lia).
    assert (HDIw : DI m1 (wbytes M1 (zw (W + ds_strstart X)) bs) (set_window (set_strm X st1) w')).
    { apply DI_st_win_f; [exact HDI1 | lia | lia | | | ].
      - intros j Hj. apply Hib. lia.
      - subst w'. rewrite arr_len_upd. reflexivity.
      - intros i Hi. subst w'. cbn [ds_window set_strm]. rewrite Ein, (DStA6a_L.upd_slice_getA (ds_window X)) by lia.
        rewrite Z2Nat.id by lia. reflexivity. }
    destruct (win_postA m1 M1 M2 (set_strm X st1) (set_window (set_strm X st1) w') (ds_strstart X) bs regs0
                HDI1 HAF1 HSPL1 HFRM1 ltac:(lia) ltac:(lia) HDIw Hag2 HG2)
      as (HDI2 & HAF2 & HSPL2 & HFRM2).
    set (Xw := set_window (set_strm X st1) w') in *.
    (* the bytes just copied, for the checksum *)
    assert (Hrd2 : rdn s6a_segs M2 (zw (W + ds_strstart X)) (length bs) = Some bs).
    { rewrite (rdn_agree_out s6a_segs _ (wbytes M1 (zw (W + ds_strstart X)) bs) M2 (W + ds_strstart X) (length bs) Hag2);
        [| intros x Hx [Hin|[]]; cbn in Hin; unfold AM_STK in Hin; lia | lia | lia].
      pose proof (rdn_wbytes_hit s6a_segs bs M1 (zw (W + ds_strstart X))) as Hh'.
      rewrite u_zw_small in Hh' by lia. apply Hh'. lia. }
    assert (EbZ : bZ bs = arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n).
    { subst bs. rewrite bZ_fbytes_slice; [| intros i Hi; apply Hib; lia].
      unfold arr_slice. rewrite Ein. reflexivity. }
    (* the model: the read and the tail's state *)
    assert (Hrn : rb_nA X n = n) by (unfold rb_nA; destruct (Z.ltb_spec n (cs_avail_in (ds_strm X))); lia).
    assert (EMR : forall st2, ds_strm (set_strm Xw st2) = st2 ->
              st2 = (if ds_wrap X =? 1 then cset_adler st1 (adler32_upd (cs_adler st1) (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n))
                     else if ds_wrap X =? 2 then cset_adler st1 (crc32_upd (cs_adler st1) (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X)) n))
                     else st1) ->
              MRDA X n = set_insert (set_strstart (set_strm (set_strm Xw st2) (DStA6a_A.rb_ioA (ds_strm (set_strm Xw st2)) n))
                                                  (ds_strstart (set_strm Xw st2) + n))
                                    (DStA6a_P.m7_ins ds (set_strm Xw st2) n)).
    { intros st2 _ Est2. unfold MRDA. rewrite (proj2 (Z.eqb_neq _ 0) Z0). cbn [negb].
      rewrite (read_buf_win_eqA X (ds_strstart X) n Hw), Hrn, (proj2 (Z.eqb_neq _ 0) Z0).
      subst st2 Xw w' st1. unfold DStA6a_A.rbx_csA, DStA6a_P.m7_ins. rewrite <- Ews. cbv zeta.
      destruct (ds_wrap X =? 1); [| destruct (ds_wrap X =? 2)]; kref. }
    (* the registers the rest reads, through the copy *)
    assert (B24 : getr R2 24 = zw S) by (rewrite (Hfr2 24%bv eq_refl); exact A24).
    assert (B25 : getr R2 25 = zw 2147450880) by (rewrite (Hfr2 25%bv eq_refl), (Hfr1 25%bv eq_refl); exact Q25).
    assert (B26 : getr R2 26 = zw (S + 5928)) by (rewrite (Hfr2 26%bv eq_refl), (Hfr1 26%bv eq_refl); exact Q26).
    assert (B23 : getr R2 23 = zw (S / 2 ^ 3 + 2147450880)) by (rewrite (Hfr2 23%bv eq_refl), (Hfr1 23%bv eq_refl); exact Q23).
    assert (B27 : getr R2 27 = zw strm) by (rewrite (Hfr2 27%bv eq_refl); exact A27).
    assert (B9 : getr R2 9 = zw (strm / 2 ^ 3 + 2147450880)) by (rewrite (Hfr2 9%bv eq_refl); exact A9).
    assert (B8 : getr R2 8 = zw (W + ds_strstart X)) by (rewrite (Hfr2 8%bv eq_refl); exact A8).
    assert (B20 : getr R2 20 = zw n) by (rewrite (Hfr2 20%bv eq_refl); exact A20).
    assert (B22 : getr R2 22 = zw n) by (rewrite (Hfr2 22%bv eq_refl); exact A22).
    assert (B18 : getr R2 18 = getr regs 18) by (rewrite (Hfr2 18%bv eq_refl), (Hfr1 18%bv eq_refl); reflexivity).
    assert (B21 : getr R2 21 = getr regs 21) by (rewrite (Hfr2 21%bv eq_refl), (Hfr1 21%bv eq_refl); reflexivity).
    (* +0xe58: the wrap test *)
    destruct (m3A R2 m1 M2 Xw n HDI2 HAF2 HSPL2 B24 B25 C2 B27 B8 B20 Hw Had ltac:(lia)
                ltac:(change (0 <= W + ds_strstart X < 2 ^ 63); lia))
      as (R3 & Hms3 & B & B23z & Hfr3).
    unfold DStA6a_P.m3_pc, DStA6a_P.m3_ra in Hms3, B.
    assert (Hn2 : 0 < n <= 2 * ws) by lia.
    (* the registers through m3A's frame [1; 10; 11; 12; 19; 23] *)
    assert (D24 : getr R3 24 = zw S) by (rewrite (Hfr3 24%bv eq_refl); exact B24).
    assert (D25 : getr R3 25 = zw 2147450880) by (rewrite (Hfr3 25%bv eq_refl); exact B25).
    assert (D26 : getr R3 26 = zw (S + 5928)) by (rewrite (Hfr3 26%bv eq_refl); exact B26).
    assert (D2 : getr R3 2 = zw SP) by (rewrite (Hfr3 2%bv eq_refl); exact C2).
    assert (D27 : getr R3 27 = zw strm) by (rewrite (Hfr3 27%bv eq_refl); exact B27).
    assert (D9 : getr R3 9 = zw (strm / 2 ^ 3 + 2147450880)) by (rewrite (Hfr3 9%bv eq_refl); exact B9).
    assert (D20 : getr R3 20 = zw n) by (rewrite (Hfr3 20%bv eq_refl); exact B20).
    assert (D22 : getr R3 22 = zw n) by (rewrite (Hfr3 22%bv eq_refl); exact B22).
    assert (D18 : getr R3 18 = getr regs 18) by (rewrite (Hfr3 18%bv eq_refl); exact B18).
    assert (D21 : getr R3 21 = getr regs 21) by (rewrite (Hfr3 21%bv eq_refl); exact B21).
    Local Ltac ck_tail Hfr4 Hfr5 Hfr6 E23 :=
      lazymatch goal with D24 : getr ?R3 24 = _ |- _ =>
        split; [rewrite (Hfr6 24%bv eq_refl), (Hfr5 24%bv eq_refl), (Hfr4 24%bv eq_refl); exact D24|];
        split; [rewrite (Hfr6 27%bv eq_refl), (Hfr5 27%bv eq_refl), (Hfr4 27%bv eq_refl); assumption|];
        split; [rewrite (Hfr6 25%bv eq_refl), (Hfr5 25%bv eq_refl), (Hfr4 25%bv eq_refl); assumption|];
        split; [rewrite (Hfr6 2%bv eq_refl), (Hfr5 2%bv eq_refl), (Hfr4 2%bv eq_refl); assumption|];
        split; [rewrite (Hfr6 23%bv eq_refl); exact E23|];
        split; [rewrite (Hfr6 26%bv eq_refl), (Hfr5 26%bv eq_refl), (Hfr4 26%bv eq_refl); assumption|];
        split; [rewrite (Hfr6 18%bv eq_refl), (Hfr5 18%bv eq_refl), (Hfr4 18%bv eq_refl); assumption|];
        split; [rewrite (Hfr6 21%bv eq_refl), (Hfr5 21%bv eq_refl), (Hfr4 21%bv eq_refl); assumption | k34A_chain]
      end.
    destruct (Z.eqb_spec (ds_wrap X) 1) as [W1|W1]; [| destruct (Z.eqb_spec (ds_wrap X) 2) as [W2|W2]].
    + (* wrap 1: adler32 *)
      change (ds_wrap Xw) with (ds_wrap X) in Hms3, B. rewrite W1 in Hms3, B. cbn [Z.eqb Pos.eqb] in Hms3, B.
      cbv beta iota in Hms3, B.
      destruct (B (or_introl eq_refl)) as (B10 & B11 & B12 & B1 & B19 & B23' ).
      destruct (call_adlW R3 m1 M2 Xw (ds_strstart X) bs ((waddr! (AddrA.f_deflate_stored + 0xebc)) : word) HDI2 HAF2
                  ltac:(apply ret_ok_even; reflexivity) Hrd2 ltac:(lia) ltac:(lia) ltac:(lia)
                  (Hcan W1) Had B1 D2 B10 B11 ltac:(rewrite LB; exact B12))
        as (R4 & M3 & Hms4 & E10 & Hfr4 & Hag4 & HG4).
      destruct (ck_postA ADLER_FR6A m1 M2 M3 Xw regs0 ltac:(unfold ADLER_FR6A; lia) HDI2 HAF2 HSPL2 HFRM2 Hag4 HG4)
        as (HDI3 & HAF3 & HSPL3 & HFRM3).
      set (v := adler32_upd (cs_adler (ds_strm Xw)) (bZ bs)) in *.
      pose proof (adler32_model_canon (cs_adler (ds_strm Xw)) (bZ bs)) as ((V0 & V1) & _).
      assert (Hv : 0 <= v < 2 ^ 64) by (unfold v, adler32_upd; lia).
      destruct (m4A R4 m1 M3 Xw v HDI3 HAF3 HSPL3
                  ltac:(rewrite (Hfr4 24%bv eq_refl); exact D24) ltac:(rewrite (Hfr4 25%bv eq_refl); exact D25)
                  ltac:(rewrite (Hfr4 2%bv eq_refl); exact D2) ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19)
                  ltac:(rewrite (Hfr4 23%bv eq_refl); exact B23') E10 Hv)
        as (R5 & Hms5 & E23 & Hfr5).
      pose proof HDI3 as (_ & (_ & _ & _ & Zs3 & _) & _).
      pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m1 M3 Xw (cset_adler (ds_strm Xw) v) 96 8%nat v HDI3
                    (zsl_upd_adler s6a_segs M3 strm zp S (ds_strm Xw) v Zs3 ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                    ltac:(reflexivity) ltac:(reflexivity) ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia)
                    ltac:(lia) ltac:(lia)) as HDI4.
      set (M4 := wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v)) in *.
      assert (AG4 : agree_out [(strm, 112)] M3 M4) by (subst M4; strm_agree).
      pose proof (AF_strm_agree M3 M4 HAF3 AG4) as HAF4. pose proof (top_strm M3 M4 AG4) as T4.
      pose proof (SPLA_top M3 M4 HSPL3 T4) as HSPL4. pose proof (FRMSA_top M3 M4 regs0 HFRM3 T4) as HFRM4.
      set (Xa := set_strm Xw (cset_adler (ds_strm Xw) v)) in *.
      (* +0xf00 *)
      destruct (m7A R5 m1 M4 Xa n HDI4 HAF4 HSPL4
                  ltac:(rewrite (Hfr5 24%bv eq_refl), (Hfr4 24%bv eq_refl); exact D24)
                  ltac:(rewrite (Hfr5 26%bv eq_refl), (Hfr4 26%bv eq_refl); exact D26)
                  ltac:(rewrite (Hfr5 25%bv eq_refl), (Hfr4 25%bv eq_refl); exact D25)
                  ltac:(rewrite (Hfr5 2%bv eq_refl), (Hfr4 2%bv eq_refl); exact D2)
                  ltac:(rewrite (Hfr5 27%bv eq_refl), (Hfr4 27%bv eq_refl); exact D27)
                  ltac:(rewrite (Hfr5 9%bv eq_refl), (Hfr4 9%bv eq_refl); exact D9)
                  ltac:(rewrite (Hfr5 20%bv eq_refl), (Hfr4 20%bv eq_refl); exact D20)
                  ltac:(rewrite (Hfr5 22%bv eq_refl), (Hfr4 22%bv eq_refl); exact D22)
                  Hn2 ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia)
                  ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia))
        as (R6 & Hms6 & Hfr6).
      destruct (m7_postA m1 M4 Xa n regs0 HDI4 HAF4 HSPL4 HFRM4 ltac:(lia) ltac:(subst Xa Xw st1; cbn; lia)
                  ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia)
                  ltac:(subst Xa Xw st1; cbn; lia))
        as (HDI7 & HAF7 & HSPL7 & HFRM7).
      exists R6, (DStA6a_P.m7_mem S p zp ds M4 Xa n). split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
        eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5 | exact Hms6]. }
      split.
      { eapply DI_eqst; [exact HDI7|]. symmetry. apply (EMR (cset_adler (ds_strm Xw) v) eq_refl).
        subst v. rewrite EbZ. reflexivity. }
      split; [exact HAF7|]. split; [exact HSPL7|]. split; [exact HFRM7|].
      ck_tail Hfr4 Hfr5 Hfr6 E23.
    + (* wrap 2: crc32 *)
      change (ds_wrap Xw) with (ds_wrap X) in Hms3, B. rewrite W2 in Hms3, B. cbn [Z.eqb Pos.eqb] in Hms3, B.
      cbv beta iota in Hms3, B.
      destruct (B (or_intror eq_refl)) as (B10 & B11 & B12 & B1 & B19 & B23').
      destruct (call_crcW R3 m1 M2 Xw (ds_strstart X) bs ((waddr! (AddrA.f_deflate_stored + 0xef0)) : word) HDI2 HAF2
                  ltac:(apply ret_ok_even; reflexivity) Hrd2 ltac:(lia) ltac:(lia) ltac:(lia)
                  Had B1 D2 B10 B11 ltac:(rewrite LB; exact B12))
        as (R4 & M3 & Hms4 & E10 & Hfr4 & Hag4 & HG4).
      destruct (ck_postA CRC_FR6A m1 M2 M3 Xw regs0 ltac:(unfold CRC_FR6A; lia) HDI2 HAF2 HSPL2 HFRM2 Hag4 HG4)
        as (HDI3 & HAF3 & HSPL3 & HFRM3).
      set (v := crc32_upd (cs_adler (ds_strm Xw)) (bZ bs)) in *.
      pose proof (crc32_upd_range (cs_adler (ds_strm Xw)) (bZ bs) (proj1 (Forall_forall _ _) (bZ_range bs))) as Vr.
      assert (Hv : 0 <= v < 2 ^ 64) by (unfold v; lia).
      destruct (m5A R4 m1 M3 Xw v HDI3 HAF3 HSPL3
                  ltac:(rewrite (Hfr4 24%bv eq_refl); exact D24) ltac:(rewrite (Hfr4 25%bv eq_refl); exact D25)
                  ltac:(rewrite (Hfr4 2%bv eq_refl); exact D2) ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19)
                  ltac:(rewrite (Hfr4 23%bv eq_refl); exact B23') E10 Hv)
        as (R5 & Hms5 & E23 & Hfr5).
      pose proof HDI3 as (_ & (_ & _ & _ & Zs3 & _) & _).
      pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m1 M3 Xw (cset_adler (ds_strm Xw) v) 96 8%nat v HDI3
                    (zsl_upd_adler s6a_segs M3 strm zp S (ds_strm Xw) v Zs3 ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                    ltac:(reflexivity) ltac:(reflexivity) ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia)
                    ltac:(lia) ltac:(lia)) as HDI4.
      set (M4 := wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v)) in *.
      assert (AG4 : agree_out [(strm, 112)] M3 M4) by (subst M4; strm_agree).
      pose proof (AF_strm_agree M3 M4 HAF3 AG4) as HAF4. pose proof (top_strm M3 M4 AG4) as T4.
      pose proof (SPLA_top M3 M4 HSPL3 T4) as HSPL4. pose proof (FRMSA_top M3 M4 regs0 HFRM3 T4) as HFRM4.
      set (Xa := set_strm Xw (cset_adler (ds_strm Xw) v)) in *.
      destruct (m7A R5 m1 M4 Xa n HDI4 HAF4 HSPL4
                  ltac:(rewrite (Hfr5 24%bv eq_refl), (Hfr4 24%bv eq_refl); exact D24)
                  ltac:(rewrite (Hfr5 26%bv eq_refl), (Hfr4 26%bv eq_refl); exact D26)
                  ltac:(rewrite (Hfr5 25%bv eq_refl), (Hfr4 25%bv eq_refl); exact D25)
                  ltac:(rewrite (Hfr5 2%bv eq_refl), (Hfr4 2%bv eq_refl); exact D2)
                  ltac:(rewrite (Hfr5 27%bv eq_refl), (Hfr4 27%bv eq_refl); exact D27)
                  ltac:(rewrite (Hfr5 9%bv eq_refl), (Hfr4 9%bv eq_refl); exact D9)
                  ltac:(rewrite (Hfr5 20%bv eq_refl), (Hfr4 20%bv eq_refl); exact D20)
                  ltac:(rewrite (Hfr5 22%bv eq_refl), (Hfr4 22%bv eq_refl); exact D22)
                  Hn2 ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia)
                  ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia))
        as (R6 & Hms6 & Hfr6).
      destruct (m7_postA m1 M4 Xa n regs0 HDI4 HAF4 HSPL4 HFRM4 ltac:(lia) ltac:(subst Xa Xw st1; cbn; lia)
                  ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia) ltac:(subst Xa Xw st1; cbn; lia)
                  ltac:(subst Xa Xw st1; cbn; lia))
        as (HDI7 & HAF7 & HSPL7 & HFRM7).
      exists R6, (DStA6a_P.m7_mem S p zp ds M4 Xa n). split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
        eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5 | exact Hms6]. }
      split.
      { eapply DI_eqst; [exact HDI7|]. symmetry. apply (EMR (cset_adler (ds_strm Xw) v) eq_refl).
        subst v. rewrite EbZ. reflexivity. }
      split; [exact HAF7|]. split; [exact HSPL7|]. split; [exact HFRM7|].
      ck_tail Hfr4 Hfr5 Hfr6 E23.
    + (* wrap 0: no checksum *)
      assert (W0 : ds_wrap X = 0) by lia.
      change (ds_wrap Xw) with (ds_wrap X) in Hms3. rewrite W0 in Hms3. cbn [Z.eqb Pos.eqb] in Hms3. cbv beta iota in Hms3.
      destruct (m7A R3 m1 M2 Xw n HDI2 HAF2 HSPL2 D24 D26 D25 D2 D27 D9 D20 D22
                  Hn2 ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia)
                  ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia))
        as (R6 & Hms6 & Hfr6).
      destruct (m7_postA m1 M2 Xw n regs0 HDI2 HAF2 HSPL2 HFRM2 ltac:(lia) ltac:(subst Xw st1; cbn; lia)
                  ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia) ltac:(subst Xw st1; cbn; lia)
                  ltac:(subst Xw st1; cbn; lia))
        as (HDI7 & HAF7 & HSPL7 & HFRM7).
      exists R6, (DStA6a_P.m7_mem S p zp ds M2 Xw n). split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3 | exact Hms6]. }
      split.
      { eapply DI_eqst; [exact HDI7|]. symmetry.
        replace Xw with (set_strm Xw st1) by (subst Xw; reflexivity).
        apply (EMR st1 eq_refl). reflexivity. }
      split; [exact HAF7|]. split; [exact HSPL7|]. split; [exact HFRM7|].
      split; [rewrite (Hfr6 24%bv eq_refl); exact D24|]. split; [rewrite (Hfr6 27%bv eq_refl); exact D27|].
      split; [rewrite (Hfr6 25%bv eq_refl); exact D25|]. split; [rewrite (Hfr6 2%bv eq_refl); exact D2|].
      split; [rewrite (Hfr6 23%bv eq_refl), (B23z W0); exact B23|]. split; [rewrite (Hfr6 26%bv eq_refl); exact D26|].
      split; [rewrite (Hfr6 18%bv eq_refl); exact D18|]. split; [rewrite (Hfr6 21%bv eq_refl); exact D21 | k34A_chain].
Qed.

End Walk.
End FXG.
