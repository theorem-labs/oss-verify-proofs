(*            (shared C5               , rules                ):                             ,                 11-15 text                          (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                RETARGET (   ,           ,            ): FRi and FRis carried the 11-15 image range and image-shadow
   literals; on AU they state the placed AU DeflKitF6a's forms (DKF / dkf_open / dkf_imgsh,     ), as DflA6a_1          
   DATA CHECK: no literal here comes from image contents. decscan (          , image upper bounds included) finds no other
   decimal inside either image or its shadow; the hex literals are offsets added to the deflate function (dis-compared
   EQUAL Both vs AU,                                   ); the rest are sizes (frames, stack windows, the configuration
   table's 160 bytes), deflate_state / z_stream offsets, C constants, the shadow base and bit bounds. 0 replay lines. *)
(*        (                ), seat of               deflate() on the both image, the block test (D_BLK f + 0x24d0, D_BLKF f + 0x24e8) and the strategy dispatch (f + 0x2504 -> the block function's call), made by                          from the ASan text and the runs' files of the filed follower b4_sym4. What the both code changes (both-patched.dis, deflate's listing;                 its absolute start address dropped, symbol + offset rule): the code points; the registers at a block-part entry are the laid DeflStgA's dreg_of D_BLK (the shadow base s5, S s3, S + 40 s0, flush a1, strm a2, strm + 32 and its shadow address s4 / s6, S + 8 and its shadow address s7 / s8), so GBR has ten conjuncts and GBK eight (b4's GCK of DflA6a_A); the status test reads S + 8 through s7 / s8, not through frame cells; THE TABLE CALL LOADS s4, s6, s7, s8 AND flush BACK FROM THE STAGE FRAME (SP + 64, + 56, + 88, + 96, + 120) before its `jalr`, so gb_dispA takes SPLD and says a1 = flush at the callee's entry; the return points are f + 0x255c (deflate_stored), f + 0x2550 (deflate_huff), f + 0x2584 (deflate_rle), f + 0x25e0 (the table's function). The other comments are the ASan text's. *)
(* reloc14 5635b0e3664b1eb3fb0e61a3ef904a08 *)
(*                    (ASan deflate() G4, footprint form): deflate()'s block part, the block test and the strategy dispatch: from D_BLK (+0x2114) or D_BLKF (+0x212c) to the dispatch (+0x2148), to Z_OK through the epilogue (no input, no lookahead, flush 0), or to D_TRL (status FINISH) (gb_testA, gb_testfA); from the dispatch to the lz function's entry (stored by level 0, huff / rle by strategy, else configuration_table[level].func) (gb_dispA). Kit: DflA6a_1's (               ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflKitF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import DeflStgA.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DeflPremA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require RefDeflateHdr5.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require DflA6a_1.
Import DflA6a_1.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint) (K : Z).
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
Local Abbreviation SP := (sp - 256).
Local Abbreviation FR := DEFL_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - K) K.
Proof using HF. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrAU.img_lo (AddrAU.img_hi - AddrAU.img_lo).
Proof using HF. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRis : rng RNG (shadow_of AddrAU.img_lo) (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo).
Proof using HF. exact (dkf_imgsh _ _ _ _ _ _ _ HF). Qed.
Lemma FRs : rng RNG S 5968.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRp : rng RNG PB PBL.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRz : rng RNG strm 112.
Proof using HF. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRsd : rng RNG (S / 2 ^ 3 + 2147450880) ((S + 5968 - 1) / 2 ^ 3 - S / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _). unfold ds6_SIZE in HS.
  exact (wsr_divK RNG S 5968 ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRpd : rng RNG (PB / 2 ^ 3 + 2147450880) ((PB + PBL - 1) / 2 ^ 3 - PB / 2 ^ 3 + 1).
Proof using HF HWF.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HP & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  exact (wsr_divK RNG PB PBL ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRzd : rng RNG (strm / 2 ^ 3 + 2147450880) ((strm + 112 - 1) / 2 ^ 3 - strm / 2 ^ 3 + 1).
Proof using HF HH.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & Hz & _). unfold zsl_SIZE in Hz.
  exact (wsr_divK RNG strm 112 ltac:(lia) ltac:(lia) H).
Qed.

(*                (proof only): FRis at a numeral type for lia, the numerals computed here by vm_compute (     no
   address literal in the text) *)
Local Ltac frisN :=
  let a := eval vm_compute in (shadow_of AddrAU.img_lo) in
  let b := eval vm_compute in (shadow_of AddrAU.img_hi - shadow_of AddrAU.img_lo) in
  constr:(FRis : rng RNG a b).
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
      | context [S] => eapply (rng_acc_litZ _ _ _ _ _ _ FRsd); [reflexivity | lia | div_lia0]
      | _ => let F := frisN in eapply (rng_acc_litZ _ _ _ _ _ _ F); [reflexivity | lia | div_lia0]
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_strm p] => acc_by FRz
      | context [p_pending_buf p] => acc_by FRp
      | context [S] => acc_by FRs
      | _ => first [acc_by FRi | let F := frisN in acc_by F]
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topD : forall (m : word -> option byte) (b : Z) bs,
  AF m -> sp - FR <= b -> b + Z.of_nat (length bs) <= sp -> AF (wbytes m (zw b) bs).
Proof using HL.
  intros m b bs HAF Hb0 Hb1. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO in HHI.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA [(b, Z.of_nat (length bs))] m); [exact HAF | | | ].
  - apply agree_out_wbytes; [apply agree_out_refl | lia | lia | apply sub_franges_here; lia].
  - intros x [Hx|[]]. cbn in Hx. unfold SHB, HIGHMEM_LO. unfold DEFL_FR6a in *. lia.
  - intros x [Hx|[]] Hi. cbn in Hx. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi].
    unfold ZRF. cbn [in_franges]. left. unfold DEFL_FR6a in *. lia.
Qed.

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
            | symexF_acc
            | spill_rd ].

(* the value variables 32 .. 35 every run carries: S, SP, flush, strm *)
Definition dfVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6); (35%nat, 2 ^ 63)].

Local Ltac run_cfg C0 pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dfVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in C0 in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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

Lemma cell_write_same_eqD : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the six flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4D by lia; reflexivity
        | rewrite mod8_offD by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | let E := fresh "E" in
          assert (E : flush = 0 \/ flush = 1 \/ flush = 2 \/ flush = 3 \/ flush = 4 \/ flush = 5)
            by (pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH); lia);
          destruct E as [E|[E|[E|[E|[E|E]]]]]; rewrite E; reflexivity
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offD : forall M (B c1 c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw (B + c1)) bs) (B + c2) w2 v.
Proof using .
  intros M B c1 c2 w2 bs v Hc Hb HB0 HB1.
  apply andb_prop in Hb as [Hb H5]. apply andb_prop in Hb as [Hb H4]. apply andb_prop in Hb as [Hb H3].
  apply andb_prop in Hb as [H1 H2]. apply Z.leb_le in H1, H2, H3, H4.
  apply cell_write_other; [exact Hc | lia | lia | lia | lia |].
  apply Bool.orb_true_iff in H5. destruct H5 as [H5|H5]; apply Z.leb_le in H5; lia.
Qed.

Lemma cell_wo_off0D : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 256) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 256)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 256 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof using .
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offD; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqD; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqD; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 256, HB1 : sp - 256 + 256 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offD; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0D; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

(* the base memory's change across a run's own-frame stores *)
Local Ltac own_agree :=
  repeat (apply agree_out_wbytes; [| lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                                 | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia]);
  apply agree_out_refl.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE in H.

Lemma wbytes_localD : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof using .
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a's DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_top2D : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof using HL.
  intros m1 m X a bs (HB & HR & HS3) Ha0 Ha1.
  pose proof (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) as HRL.
  pose proof HR as (Cw & Cp & Ch & Zs & Zi & Zo & (HRC & HRD & HAG & MF & HGR) & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold DEFL_FR6a in *.
  split; [apply (BR_st_frame _ _ _ _ _ _ _ _ _ _ _ HH); [exact HB | unfold DEFL_FR6a; lia | lia]|].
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
  split; [intros x Hx; apply wbytes_localD; exact (HAG x Hx)|]. split; [apply mapped_wbytes; exact MF|].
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
          pose proof (DI_st_top2D mb M1 X a bs H1 ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topD M1 a bs H1' ltac:(unfold DEFL_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(** * The scalar stores the front and the stages make: status (S + 8), wrap (S + 48), last_flush (S + 76), and the
    stream's msg (strm + 48) and adler (strm + 96) (U: Defl6u_1's BR_st / DI_st, Defl6u_E8's DI_st_msg) *)
Local Abbreviation BRm := (BR s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc
                              (DeflKit6a.Fd S p zp ds sp K) mem S p PBL).
Local Ltac other9D A := apply cells_write_other; rewrite ?length_Z_to_le_bytes; try (cbn; lia); exact A.
Local Ltac scalar_headD UPD :=
  intros m s v HB; pose proof HB as (A & B & C & D & E & G & H & I & J);
  pose proof (BRH_d _ _ _ _ _ _ _ _ _ _ _ HH) as (HS & HPB & Hdisj & _); unfold BitsLib.BR, ds6_SIZE, dsl_SIZE in *;
  split; [apply UPD; unfold ds6_SIZE, dsl_SIZE; try lia; exact A|];
  split; [unfold ds6a_arrays in *; apply arrays_write_gap; rewrite ?length_Z_to_le_bytes; unfold dsl_SIZE; try (cbn; lia); exact B|];
  split; [exact C|];
  split; [dsred; other9D D|];
  split; [dsred; exact E|];
  split; [apply agree_out_wbytes; rewrite ?length_Z_to_le_bytes; try (cbn; lia);
          [exact G | intros x Hx; apply (HFS_d S p zp ds sp K); cbn in Hx; unfold ds6_SIZE, dsl_SIZE; lia]|];
  split; [apply mapped_wbytes; exact H|]; split; [apply mapped_wbytes; exact I|];
  intros x Hx; apply wbytes_grows; exact (J x Hx).

Lemma BR_st_statusD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 8)) (Z_to_le_bytes 4 v)) (set_status s v).
Proof using HH. scalar_headD (dsl_upd_status s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_wrapD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 48)) (Z_to_le_bytes 4 v)) (set_wrap s v).
Proof using HH. scalar_headD (dsl_upd_wrap s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.
Lemma BR_st_last_flushD : forall m s v, BRm m s -> BRm (wbytes m (zw (S + 76)) (Z_to_le_bytes 4 v)) (set_last_flush s v).
Proof. scalar_headD (dsl_upd_last_flush s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_l_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_d_desc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.d_static_bl_desc). Qed.

Local Ltac di_scalarD BRL :=
  intros m1 m X v a HDI Ea; subst a; destruct HDI as (HB & HR & HS3); split;
  [ apply BRL; exact HB
  | split; [ dsred; eapply (RZ_st_S _ _ _ _ _ _ _ _ _ _ _ HH); [exact HR | exact HB | lia | rewrite length_Z_to_le_bytes; lia]
           | dsred; exact HS3 ] ].

Lemma DI_st_statusD : forall m1 m X v a, DI m1 m X -> a = S + 8 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_status X v).
Proof using HH. di_scalarD BR_st_statusD. Qed.
Lemma DI_st_wrapD : forall m1 m X v a, DI m1 m X -> a = S + 48 -> DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_wrap X v).
Proof using HH. di_scalarD BR_st_wrapD. Qed.
Lemma DI_st_last_flushD : forall m1 m X v a, DI m1 m X -> a = S + 76 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 4 v)) (set_last_flush X v).
Proof. di_scalarD BR_st_last_flushD. Qed.

Lemma zsl_upd_msgD : forall mem' strm' p' S' st v,
  zsl_scalars s6a_segs mem' strm' p' S' st -> 0 <= strm' -> strm' + zsl_SIZE <= 2 ^ 64 ->
  zsl_scalars s6a_segs (wbytes mem' (zw (strm' + 48)) (Z_to_le_bytes 8 (zp_msg p' v))) strm' p' S' (cset_msg st v).
Proof using .
  intros mem' strm' p' S' st v H HS0 HS1.
  exact (fields_write_field s6a_segs mem' strm' _ _ zsl_SIZE 6 48 8%nat (zp_msg p' v) H eq_refl
           ltac:(vm_compute; reflexivity) zsl_layout_within HS0 HS1).
Qed.

Lemma cset_msg_ioD : forall st v,
  cs_input (cset_msg st v) = cs_input st /\ cs_out_rev (cset_msg st v) = cs_out_rev st /\ cs_avail_out (cset_msg st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_msgD : forall m1 m X v a, DI m1 m X -> a = strm + 48 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 (zp_msg zp v))) (set_strm X (cset_msg (ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI ->. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_msg_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_msgD m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Lemma cset_adler_ioD : forall st v,
  cs_input (cset_adler st v) = cs_input st /\ cs_out_rev (cset_adler st v) = cs_out_rev st /\ cs_avail_out (cset_adler st v) = cs_avail_out st.
Proof using . intros st v. destruct st; repeat split; reflexivity. Qed.

Lemma DI_st_adlerD : forall m1 m X v a, DI m1 m X -> a = strm + 96 -> 0 <= v < 2 ^ 64 ->
  DI m1 (wbytes m (zw a) (Z_to_le_bytes 8 v)) (set_strm X (cset_adler (ds_strm X) v)).
Proof using HH.
  intros m1 m X v a HDI -> Hv. pose proof HDI as (HB & HR & HS3). pose proof HR as (_ & _ & _ & Zs & _ & _ & _ & HC).
  pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (cset_adler_ioD (ds_strm X) v) as (E1 & E2 & E3).
  apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | | exact E1 | exact E2 | rewrite E2, E3; exact Eout | rewrite E3; exact Hao | lia | cbn; lia].
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS0 & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  apply (zsl_upd_adler s6a_segs m strm zp S (ds_strm X) v Zs); [lia | unfold zsl_SIZE; lia].
Qed.

Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.



(* the stops of the block part (the both image: the dispatch, D_TRL, the epilogue, the five block functions) *)
Definition dfCA4 : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2504)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2814)); (addr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2c08));
       OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast; OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow] [].

(* the registers every block-part entry has (dregA D_BLK's = D_BLKF's; the both image: the laid DeflStgA's
   dreg_of D_BLK, in its order: sp, the shadow base s5, S s3, S + 40 s0, flush a1, strm a2, strm + 32 and its shadow
   address s4 / s6, S + 8 and its shadow address s7 / s8) *)
Definition GBR (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 12 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw strm
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 32) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 8) / 2 ^ 3 + 2147450880).

(* its callee-saved part (what the block part keeps across the lz call; the both image: DflA6a_A's GCK) *)
Definition GBK (R : bvmap 5 word) : Prop :=
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 2 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw SP /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 21 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 2147450880 /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 8 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 40)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 20 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (strm + 32) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 22 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((strm + 32) / 2 ^ 3 + 2147450880)
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 23 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (S + 8) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ((S + 8) / 2 ^ 3 + 2147450880).

Lemma GBR_of_dreg : forall g X R, (g = D_BLK \/ g = D_BLKF) -> dregA S p flush sp g X R -> GBR R.
Proof using .
  intros g X R Hg H.
  assert (E : forall r v, In (r, v) [(2%bv, SP); (21%bv, 2147450880); (19%bv, S); (8%bv, S + 40); (11%bv, flush);
                                     (12%bv, strm); (20%bv, strm + 32); (22%bv, (strm + 32) / 2 ^ 3 + 2147450880);
                                     (23%bv, S + 8); (24%bv, (S + 8) / 2 ^ 3 + 2147450880)] ->
                          getr R r = zw v) by (destruct Hg as [-> | ->]; exact H).
  unfold GBR. repeat split; apply E; cbn [In]; repeat (first [left; reflexivity | right]).
Qed.

Lemma GBK_of_GBR : forall R, GBR R -> GBK R.
Proof using . intros R (A & B & C & D & _ & _ & E & F & G & H). repeat split; assumption. Qed.

(* the facts every block-part walk reads: the bounds, the shadow facts, the scalars *)
Local Ltac open_gd HDI HAF :=
  let HB := fresh "HB" in let HRZ := fresh "HRZ" in let HS3 := fresh "HS3" in
  pose proof HDI as (HB & HRZ & HS3);
  let Hsc := fresh "Hsc" in
  pose proof (BR_out _ _ _ _ _ _ _ _ _ _ _ HB) as (Hsc & _);
  let Zs := fresh "Zs" in
  pose proof HRZ as (_ & _ & _ & Zs & _ & _ & _ & _);
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN);
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF; pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl;
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO in HHI;
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK; unfold DEFL_FR6a in HFK, HKF;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & AS6 & AS7);
  let B47S := fresh "B47S" in let B47z := fresh "B47z" in
  assert (B47S : S + 5968 <= 2 ^ 47) by (clear - AS1; unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE in AS1; lia);
  assert (B47z : strm + 112 <= 2 ^ 47) by (clear - AS6; unfold amem_rng, SHB, HIGHMEM_LO, zsl_SIZE in AS6; lia);
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & _ & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let C8 := fresh "C8" in let C180 := fresh "C180" in let C196 := fresh "C196" in let C200 := fresh "C200" in
  let Z8 := fresh "Z8" in
  pose proof (ds6a_status _ _ _ _ Hsc) as C8; pose proof (ds6a_lookahead _ _ _ _ Hsc) as C180;
  pose proof (ds6a_level _ _ _ _ Hsc) as C196; pose proof (ds6a_strategy _ _ _ _ Hsc) as C200;
  pose proof (zsl_avail_in s6a_segs _ _ _ _ _ Zs) as Z8;
  unfold cell in C8, C180, C196, C200, Z8.

(* and the stage frame's cells (the both image: D_BLK reads SP + 104 / SP + 112; the table call loads s4, s6, s7, s8
   and flush back from SP + 64, + 56, + 88, + 96, + 120) *)
Local Ltac open_gb HDI HAF HSPL :=
  open_gd HDI HAF;
  unfold SPLD, DEFL_FR6a in HSPL;
  let L56 := fresh "L56" in let L64 := fresh "L64" in let L72 := fresh "L72" in let L80 := fresh "L80" in
  let L88 := fresh "L88" in let L96 := fresh "L96" in let L104 := fresh "L104" in let L112 := fresh "L112" in
  let L120 := fresh "L120" in let L136 := fresh "L136" in let L144 := fresh "L144" in
  pose proof HSPL as (L56 & L64 & L72 & L80 & L88 & L96 & L104 & L112 & L120 & L136 & L144);
  unfold cell in L56, L64, L72, L80, L88, L96, L104, L112, L120, L136, L144.

Local Ltac gb_run dirs rds vbx pvx :=
  run_cfg dfCA4 [(2, EVar 33%nat); (21, ELit 2147450880); (19, EVar 32%nat); (11, EVar 34%nat);
                 (23, EAdd (EVar 32%nat) (ELit 8));
                 (24, EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880))]
    40%nat dirs rds vbx pvx.

Local Ltac gb_fin :=
  lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-GB" g; fail end.


(* where the block test goes: the dispatch, Z_OK, or the trailer (deflate_blocks' condition) *)
Definition gb_test_pc (X : deflate_state) : word :=
  if RefDeflateHdr5.blocks_cond X flush then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2504)) : word)
  else if flush =? 0 then pc_epiA else dstg_pc D_TRL.

Definition GBT (X : deflate_state) : Prop :=
  0 <= cs_avail_in (ds_strm X) < 2 ^ 31 /\ 0 <= ds_lookahead X < 2 ^ 31 /\ 0 <= ds_status X < 2 ^ 31.

Local Ltac gb_close :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|]; split; [unfold GBR in *; repeat split; reg1 HR Hfr|];
    split; [first [intros Hc; discriminate Hc | intros _ Hf; contradiction | intros _ _; reg1 HR Hfr] | fr_weak Hfr]
  end.

(** * The block test from D_BLK *)
Lemma gb_testA : forall regs m1 m X,
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m -> GBR regs -> GBT X ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.dstg_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.D_BLK) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (gb_test_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ GBR R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflateHdr5.blocks_cond X flush = false -> flush = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HH.
  intros regs m1 m X HDI HAF HSPL (P2 & P21 & P19 & P8 & P11 & P12 & P20 & P22 & P23 & P24) (Hai & Hlk & Hst).
  open_gb HDI HAF HSPL.
  unfold gb_test_pc, RefDeflateHdr5.blocks_cond, Z_NO_FLUSH, FINISH_STATE, dstg_pc, pc_epiA.
  destruct (Z.eqb_spec (cs_avail_in (ds_strm X)) 0) as [A0|A0]; cbn [negb orb andb].
  - rewrite A0 in Z8.
    destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0|L0]; cbn [negb orb andb].
    + rewrite L0 in C180.
      destruct (Z.eqb_spec flush 0) as [F0|F0]; cbn [negb orb andb].
      * gb_run [false; false; false; true; true]
          [RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
             RVal (EAdd (EVar 35%nat) (ELit 8)); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0)]
          (@nil (nat * Z)) (@nil Z); gb_fin; gb_close.
      * destruct (Z.eqb_spec (ds_status X) 666) as [E6|E6]; cbn [negb orb andb].
        -- rewrite E6 in C8.
           gb_run [false; false; false; true; false; false; false]
             [RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
             RVal (EAdd (EVar 35%nat) (ELit 8)); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
             RVal (ELit 666)]
             (@nil (nat * Z)) (@nil Z); gb_fin; gb_close.
        -- gb_run [false; false; false; true; false; false; true]
             [RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
             RVal (EAdd (EVar 35%nat) (ELit 8)); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 0);
             RVal (EVar 36%nat)]
             [(36%nat, 2 ^ 31)] [ds_status X]; gb_fin; gb_close.
    + gb_run [false; false; false; false]
        [RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
             RVal (EAdd (EVar 35%nat) (ELit 8)); RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat)]
        [(36%nat, 2 ^ 31)] [ds_lookahead X]; gb_fin; gb_close.
  - gb_run [false; true]
      [RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 8)) 3) (ELit 2147450880)); RVal (ELit 0);
             RVal (EAdd (EVar 35%nat) (ELit 8)); RVal (EVar 36%nat)]
      [(36%nat, 2 ^ 31)] [cs_avail_in (ds_strm X)]; gb_fin; gb_close.
Qed.

(** * The block test from D_BLKF (the front's FINISH-state entry: no input) *)
Lemma gb_testfA : forall regs m1 m X,
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m -> GBR regs -> GBT X -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.cs_avail_in (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.DeflateState.ds_strm X) = 0 ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.dstg_pc OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.D_BLKF) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (gb_test_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ GBR R /\ (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.RefDeflateHdr5.blocks_cond X flush = false -> flush = 0 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw 0)
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [10; 13]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HH.
  intros regs m1 m X HDI HAF HSPL (P2 & P21 & P19 & P8 & P11 & P12 & P20 & P22 & P23 & P24) (Hai & Hlk & Hst) A0.
  open_gd HDI HAF.
  unfold gb_test_pc, RefDeflateHdr5.blocks_cond, Z_NO_FLUSH, FINISH_STATE, dstg_pc, pc_epiA.
  rewrite A0, Z.eqb_refl; cbn [negb orb andb].
  destruct (Z.eqb_spec (ds_lookahead X) 0) as [L0|L0]; cbn [negb orb andb].
  - rewrite L0 in C180.
    destruct (Z.eqb_spec flush 0) as [F0|F0]; cbn [negb orb andb].
    + gb_run [false; true; true] [RVal (ELit 0); RVal (ELit 0)] (@nil (nat * Z)) (@nil Z); gb_fin; gb_close.
    + destruct (Z.eqb_spec (ds_status X) 666) as [E6|E6]; cbn [negb orb andb].
      * rewrite E6 in C8.
        gb_run [false; true; false; false; false] [RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (ELit 666)]
          (@nil (nat * Z)) (@nil Z); gb_fin; gb_close.
      * gb_run [false; true; false; false; true] [RVal (ELit 0); RVal (ELit 0); RVal (ELit 0); RVal (EVar 36%nat)]
          [(36%nat, 2 ^ 31)] [ds_status X]; gb_fin; gb_close.
  - gb_run [false; false] [RVal (ELit 0); RVal (EVar 36%nat)] [(36%nat, 2 ^ 31)] [ds_lookahead X];
      gb_fin; gb_close.
Qed.

(** * The strategy dispatch: +0x2504 -> the lz function's entry, a0 = s, a1 = flush, ra = the return point *)
Definition gb_disp_pc (X : deflate_state) : word :=
  if ds_level X =? 0 then ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_stored) : word)
  else if ds_strategy X =? 2 then ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_huff) : word)
  else if ds_strategy X =? 3 then ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_rle) : word)
  else if ds_level X <=? 3 then ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_fast) : word) else ((waddr! OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate_slow) : word).

Definition gb_disp_ra (X : deflate_state) : word :=
  if ds_level X =? 0 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x255c)) : word)
  else if ds_strategy X =? 2 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2550)) : word)
  else if ds_strategy X =? 3 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2584)) : word)
  else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x25e0)) : word).

Definition GBD (X : deflate_state) (m : word -> option byte) : Prop :=
  0 <= ds_level X <= 9 /\ 0 <= ds_strategy X < 2 ^ 31
  /\ DeflPremA.relro_noneA m /\ shz0 s6a_segs m DeflPremA.CFG_TBL_A 160.

(* the entry of configuration_table[k] the dispatch reads, at the engine's constant addresses *)
Lemma gb_cfg_rdD : forall m k a sh f, DeflPremA.relro_noneA m -> shz0 s6a_segs m DeflPremA.CFG_TBL_A 160 ->
  1 <= k <= 9 ->
  a = DeflPremA.CFG_TBL_A + 16 * k + 8 -> sh = (DeflPremA.CFG_TBL_A + 16 * k + 8) / 2 ^ 3 + 2147450880 ->
  f = DeflPremA.cfg_funcA k ->
  rdn s6a_segs m (zw (0 + a)) 8 = Some (Z_to_le_bytes 8 f)
  /\ exists bs, rdn s6a_segs m (zw (0 + sh)) 1 = Some bs /\ bytes_le_to_Z bs = 0.
Proof using .
  intros m k a sh f HRO HCS Hk -> -> ->. rewrite !Z.add_0_l. split.
  - exact (DeflPremA.cfg_func_cellA m k ltac:(lia) HRO).
  - apply (sh0_rd s6a_segs m DeflPremA.CFG_TBL_A 160 _ HCS);
      unfold DeflPremA.CFG_TBL_A; lia.
Qed.

Local Ltac gd_close :=
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    exists R; split; [exact Hms|];
    split; [unfold GBK; repeat split; reg1 HR Hfr|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
    split; [reg1 HR Hfr | fr_weak Hfr]
  end.

(* configuration_table[k].func for a concrete level k (the both image: after the entry's shadow check the code
   loads s4, s6, s7, s8 back from the stage frame, then the function, then flush) *)
Local Ltac gb_cfg_case X m HRO HCS C196 :=
  lazymatch goal with Ek : ds_level X = ?k0 |- _ =>
    let k := eval vm_compute in k0 in
    let a := eval vm_compute in (DeflPremA.CFG_TBL_A + 16 * k + 8) in
    let sh := eval vm_compute in ((DeflPremA.CFG_TBL_A + 16 * k + 8) / 2 ^ 3 + 2147450880) in
    let f := eval vm_compute in (DeflPremA.cfg_funcA k) in
    let Q := fresh "Q" in let QS := fresh "QS" in
    destruct (gb_cfg_rdD m k a sh f HRO HCS ltac:(lia) ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)
                ltac:(vm_compute; reflexivity)) as (Q & QS);
    rewrite Ek in C196;
    gb_run [false; false; false; false; true; false; false; true]
      [RVal (ELit 0); RVal (ELit k); RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (EAdd (EVar 35%nat) (ELit 32));
             RVal (EAdd (EShr (EAdd (EVar 35%nat) (ELit 32)) 3) (ELit 2147450880));
             RVal (EAdd (EVar 32%nat) (ELit 8)); RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 8)) 3) (ELit 2147450880));
             RVal (ELit f); RVal (EVar 34%nat)]
      [(36%nat, 2 ^ 31)] [ds_strategy X]
  end.

Lemma gb_dispA : forall regs m1 m X,
  DI m1 m X -> AF m -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.DeflStgA.SPLD S p flush sp m -> GBR regs -> GBD X m ->
  exists R,
    OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.LibA.ExecF.mstepsF OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs RNG (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_deflate + 0x2504)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
           (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (gb_disp_pc X) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
    /\ GBK R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 1 = gb_disp_ra X /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw S /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 11 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw flush
    /\ (forall r : reg, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in r [1; 10; 11; 12; 13; 20; 22; 23; 24]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R r = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs r).
Proof using HF HH.
  intros regs m1 m X HDI HAF HSPL (P2 & P21 & P19 & P8 & P11 & P12 & P20 & P22 & P23 & P24) (Hlv & Hsg & HRO & HCS).

  open_gb HDI HAF HSPL.
  unfold gb_disp_pc, gb_disp_ra.
  destruct (Z.eqb_spec (ds_level X) 0) as [V0|V0].
  - rewrite V0 in C196.
    gb_run [false; true] [RVal (ELit 0); RVal (ELit 0)] (@nil (nat * Z)) (@nil Z); gb_fin; gd_close.
  - destruct (Z.eqb_spec (ds_strategy X) 2) as [T2|T2].
    + rewrite T2 in C200.
      gb_run [false; false; false; false; false] [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 2)]
        [(36%nat, 2 ^ 31)] [ds_level X]; gb_fin; gd_close.
    + destruct (Z.eqb_spec (ds_strategy X) 3) as [T3|T3].
      * rewrite T3 in C200.
        gb_run [false; false; false; true] [RVal (ELit 0); RVal (EVar 36%nat); RVal (ELit 0); RVal (ELit 3)]
          [(36%nat, 2 ^ 31)] [ds_level X]; gb_fin; gd_close.
      * destruct (Z.leb_spec (ds_level X) 3) as [Q3|Q3].
        -- assert (Hk : ds_level X = 1 \/ ds_level X = 2 \/ ds_level X = 3) by lia.
           destruct Hk as [Ek|[Ek|Ek]]; gb_cfg_case X m HRO HCS C196; gb_fin; gd_close.
        -- assert (Hk : ds_level X = 4 \/ ds_level X = 5 \/ ds_level X = 6 \/ ds_level X = 7 \/ ds_level X = 8
                        \/ ds_level X = 9) by lia.
           destruct Hk as [Ek|[Ek|[Ek|[Ek|[Ek|Ek]]]]]; gb_cfg_case X m HRO HCS C196; gb_fin; gd_close.
Qed.

End Walk.
End FXG.
