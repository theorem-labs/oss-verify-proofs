(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                         (claim                , row            ; planner               's written          ): the     
   DONOR route. Donor                                                           42b03f9fed4e87bd7697c50b2b20f4fe (0 replay
   lines; its 43 statement sentences equal        's,                                ; AddrA 7817ecab),           port_r4 +
             , retarget_r5 (no literal changed). Edits beyond the tools, as the family's DStA6a_2 (             ):
   RETARGET (one value): FRi is r2 DeflKitF6a's image range, rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) (11-15:
   the literals 65536        ); the zify division flag Ltac is #[local] (                  ). *)
(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the fin's stored block after _tr_stored_block: block_start += len and the inline flush_pending (+0x1114 -> _tr_flush_bits, f5aA; its return -> __asan_memcpy or the epilogue, f5cA; __asan_memcpy's return -> the epilogue, f5dA; the whole of it, f5A, against flush_pending as DStA6a_6.fp1A), each ending with a0 = 2 * last at the epilogue +0x1268; and the epilogue (+0x1268 -> ra, epiA). Kit: DStA6a_1's (               ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_L. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FlushPendF6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6A Require Import K34A.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require LiaFastL.   (*      step 3: LAST import, text-local *)
#[local] Ltac Stdlib.micromega.Lia.lia ::= LiaFastL.lia_fast.   (*      step 3 *)
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.   (*     step 1 *)
Import DStA6a_1.
From Ltac2 Require Ltac2.   (*                speed: the one-pass keep_arith below; Required, not Imported *)
(* keep_arith's filter in ONE pass (        's Ltac2 form, its DSlA6a_10; after           's A_i2wA), is_arith = this
   text's is_arith set exactly. Newest first, each Prop hypothesis that is not arithmetic is cleared unless another
   hypothesis still depends on it (a hypothesis depends only on older ones, so this reaches the old loop's fixpoint).
   Control.once: no backtracking into the filter. *)
Module KArith.
  Import Ltac2.Ltac2.
  Ltac2 rec is_arith (t : constr) : bool :=
    lazy_match! t with
    | ?a /\ ?b => if is_arith a then is_arith b else false
    | ?a \/ ?b => if is_arith a then is_arith b else false
    | ?a <-> ?b => if is_arith a then is_arith b else false
    | ~ ?a => is_arith a
    | @eq Z _ _ => true | @eq nat _ _ => true | @eq N _ _ => true | @eq positive _ _ => true | @eq bool _ _ => true
    | Z.le _ _ => true | Z.lt _ _ => true | Z.ge _ _ => true | Z.gt _ _ => true
    | le _ _ => true | lt _ _ => true | ge _ _ => true | gt _ _ => true
    | True => true | False => true
    | _ => false
    end.
  Ltac2 run () : unit :=
    Control.once (fun () =>
      Control.enter (fun () =>
        List.iter (fun (p : ident * constr option * constr) =>
                     let (h, _, t) := p in
                     if Constr.equal (Constr.type t) constr:(Prop) then
                       (if is_arith t then ()
                        else Control.once (fun () => Control.plus (fun () => Std.clear [h]) (fun _ => ())))
                     else ())
                  (List.rev (Control.hyps ())))).
End KArith.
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

(* speed (tactic only): lia uses only arithmetic hypotheses, but zify scans all of them and Z.div_mod_to_equations
   generalizes the divisions inside all of them; keep_arith keeps exactly the ones lia can use (BtA_1 profile) *)
Local Ltac is_arith T :=
  lazymatch T with
  | ?A /\ ?B => is_arith A; is_arith B
  | ?A \/ ?B => is_arith A; is_arith B
  | ?A <-> ?B => is_arith A; is_arith B
  | ~ ?A => is_arith A
  | @eq Z _ _ => idtac | @eq nat _ _ => idtac | @eq N _ _ => idtac | @eq positive _ _ => idtac | @eq bool _ _ => idtac
  | Z.le _ _ => idtac | Z.lt _ _ => idtac | Z.ge _ _ => idtac | Z.gt _ _ => idtac
  | le _ _ => idtac | lt _ _ => idtac | ge _ _ => idtac | gt _ _ => idtac
  | True => idtac | False => idtac
  end.
Local Ltac keep_arith := idtac; ltac2:(KArith.run ()).   (*                speed: the one pass (Module KArith) *)
Local Ltac lia_c := keep_arith; lia.
(* ShadowSym.sh_sep word for word, with keep_arith before each lia *)
Local Ltac sh_sep_c :=
  lazymatch goal with
  | |- ?x / 2 ^ 3 + 2147450881 <= ?b \/ ?c <= ?x / 2 ^ 3 + 2147450880 =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub a n a n x b c Ha Ha); keep_arith; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub a n b' m' x b c Ha Hb); keep_arith; lia
              end ]
  | |- ?c <= ?x / 2 ^ 3 + 2147450880 \/ ?x / 2 ^ 3 + 2147450881 <= ?b =>
      first [ match goal with
              | Ha : amem_rng ?a ?n |- _ => apply (sh_apart_sub' a n a n x b c Ha Ha); keep_arith; lia
              end
            | match goal with
              | Ha : amem_rng ?a ?n, Hb : amem_rng ?b' ?m' |- _ => apply (sh_apart_sub' a n b' m' x b c Ha Hb); keep_arith; lia
              end ]
  end.
Local Ltac div_lia0 :=
  repeat match goal with H : context [_ / 2 ^ 3] |- _ => clear H end;
  keep_arith; Z.div_mod_to_equations; lia.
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
            | lazymatch goal with |- acc_in _ _ => symexF_acc end   (*                speed: acc goals first *)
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
            | change (2 ^ 3) with 8 in *; keep_arith; Z.div_mod_to_equations; lia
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
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_off; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eq; [lia | val_eq | lia | cbn; lia]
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


Local Ltac open_m2 HDI HAF HSPL :=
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
  unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L40 & L48 & L16 & L24 & L32 & L72 & L64 & L104 & L152 & L176 & L96 & L160 & L8 & L184
                      & L120 & L112 & L0 & L208 & L80 & L128 & L144 & L88 & L136 & L56);
  unfold cell in *;
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  let T := fresh "T" in let MZm := fresh "MZm" in
  pose proof (mapped_i _ _ _ _ _ _ _ _ _ _ _ HH 6 ltac:(lia)) as T; unfold ZRF, zsl_SIZE in T; cbn [nth fst snd] in T;
  pose proof (fun x Hx => HGRm x (T x Hx)) as MZm; cbv beta in MZm; clear T;
  let A01 := fresh "A01" in let A06 := fresh "A06" in let A16 := fresh "A16" in
  apartF 0%nat 1%nat A01; apartF 0%nat 6%nat A06; apartF 1%nat 6%nat A16.

Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Local Abbreviation SPLA_top := (DStA6a_4.SPLA_top S ds flush sp).
Local Abbreviation FRMSA_top := (DStA6a_4.FRMSA_top sp).
Local Abbreviation AF_wbytes_S := (DStA6a_L.AF_wbytes_S ROM mem S p zp ds flush ra sp HA).
Local Abbreviation TOPA_wbytes_S := (DStA6a_L.TOPA_wbytes_S ROM mem S p zp ds flush ra sp HA).

Local Ltac s_post :=
  repeat first [ apply AF_wbytes_S; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia]
               | eapply DStA6a_4.TOPA_trans; [ | apply TOPA_wbytes_S; [lia | rewrite ?length_Z_to_le_bytes; cbn; lia]] ].

(* the frame [SP, sp) across a change confined elsewhere *)
Lemma top_agreeV : forall F m m', agree_out F m m' -> (forall x, in_franges F x -> x < SP \/ sp <= x) ->
  forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs m' a w v.
Proof.
  intros F m m' Hag HFx a w v Ha0 Ha1 Hc. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  unfold HIGHMEM_LO, DSTORED_FRAME6a in HHI.
  apply (cell_agree_out s6a_segs F m m' a w v Hag); [| lia | lia | exact Hc].
  intros x Hx Hin. specialize (HFx x Hin). lia.
Qed.

Lemma DI_extV : forall m1 M M' X, DI m1 M X -> (forall x, M' x = M x) -> DI m1 M' X.
Proof.
  intros m1 M M' X HDI E.
  apply (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA m1 M M' X [] HDI).
  - intros x _. exact (E x).
  - intros x [].
  - intros x [].
  - intros x Hx. rewrite E. exact Hx.
Qed.

(* zlib 1.4 (mmap-port           ): the fin tail's own stops (dsCA holds 1.3.1 ones) *)
Definition dsCAv : cfg :=
  CFG [] [] [EVar 1%nat]
      [(addr! (AddrA.f_deflate_stored + 0x1110)); (addr! (AddrA.f_deflate_stored + 0x1154));
       (addr! (AddrA.f_deflate_stored + 0x11cc)); (addr! (AddrA.f_deflate_stored + 0x125c));
       (addr! (AddrA.f_deflate_stored + 0x128c));
       AddrA.f__tr_stored_block; AddrA.f__tr_flush_bits; AddrA.f___asan_memcpy; AddrA.f_adler32; AddrA.f_crc32] [].

Local Ltac run_genv pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dsCAv in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

(** * zlib 1.4: +0x1110: block_start += len (s0, `+0x1124 sd`); s7 := strm, s1 := strm->state; _tr_flush_bits(s1),
    ret +0x1154 *)
Lemma f5aA : forall regs m1 m Y len lst,
  DI m1 m Y -> AF m -> SPLA m ->
  getr regs 9 = zw S -> getr regs 25 = zw 2147450880 -> getr regs 23 = zw (S / 2 ^ 3 + 2147450880)
  -> getr regs 2 = zw SP -> getr regs 8 = zw len -> getr regs 22 = zw lst ->
  0 <= ds_block_start Y < 2 ^ 31 -> 0 <= len < 2 ^ 31 -> 0 <= lst <= 1 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x1110)) : word) m s6a_rom)
           (mkst R ((waddr! AddrA.f__tr_flush_bits) : word)
                 (wbytes m (zw (S + 152)) (Z_to_le_bytes 8 (ds_block_start Y + len))) s6a_rom)
    /\ getr R 10 = zw S /\ getr R 1 = ((waddr! (AddrA.f_deflate_stored + 0x1154)) : word)
    /\ getr R 9 = zw S /\ getr R 23 = zw strm
    /\ (forall r : reg, reg_in r [1; 9; 10; 11; 23]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m Y len lst HDI HAF HSPL Q9 Q25 Q23 Q2 P8 P22 Hbs Hlen Hlst. open_m2 HDI HAF HSPL.
  pose proof (ds6a_block_start _ _ _ _ Hsc) as C152. pose proof (ds6a_strm _ _ _ _ Hsc) as C0.
  pose proof (zsl_state s6a_segs _ _ _ _ _ Zs) as C56. unfold cell in C152, C0, C56. rewrite Z.add_0_r in C0.
  run_genv [(9, EVar 32%nat); (25, ELit 2147450880); (23, EAdd (EShr (EVar 32%nat) 3) (ELit 2147450880));
            (2, EVar 33%nat); (8, EVar 36%nat); (22, EVar 37%nat)] 30%nat [false; false; false]
    [RVal (EAdd (EShr (EAdd (EVar 32%nat) (ELit 152)) 3) (ELit 2147450880)); RVal (ELit 0); RVal (EVar 38%nat);
     RVal (ELit 0); RVal (EVar 35%nat); RVal (ELit 0); RVal (EVar 32%nat)]
    [(36%nat, 2 ^ 31); (37%nat, 2); (38%nat, 2 ^ 31)] [len; lst; ds_block_start Y].
  all: try solve [spill_rd].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F5A" g; fail end.
  clear_aparts.
  first [ solve [ exists R; split; [exact Hms|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-F5A-MS" g end;
          match goal with |- ?g => idtac "FIN-F5A" g end; fail ].
Qed.

(** * zlib 1.4: +0x1154: _tr_flush_bits' return. s2 = S + 40, s4 its shadow, s0 = strm + 32, s8 its shadow;
    len = min(avail_out, (unsigned) pending) (s3, `+0x1184 bltu`); len == 0 ? +0x125c (`+0x118c beqz`) :
    __asan_memcpy(next_out, pending_out, len), ret +0x11cc (s5 = S + 32, s9 its shadow, s10 = the shadow base) *)
Definition f5c_pc (X : deflate_state) : word :=
  if fp_len X =? 0 then ((waddr! (AddrA.f_deflate_stored + 0x125c)) : word) else ((waddr! AddrA.f___asan_memcpy) : word).

Definition F5C_CLOB : list reg := [1; 8; 10; 11; 12; 18; 19; 20; 21; 24; 25; 26]%bv.

Local Ltac f5c_run X lst dirs rds :=
  run_genv [(9, EVar 32%nat); (23, EVar 35%nat); (25, ELit 2147450880); (2, EVar 33%nat); (22, EVar 36%nat)] 50%nat
    dirs rds
    [(36%nat, 2); (37%nat, 2 ^ 31); (38%nat, 2 ^ 32); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64)]
    [lst; ds_pending X; cs_avail_out (ds_strm X); OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)));
     PB + ds_pending_out X];
  try solve [spill_rd].

Local Ltac f5c_fin :=
  cbn beta iota; clear_aparts;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ _ _) |- _ =>
    first [ solve [ exists R; split; [exact Hms|];
                    do 3 (split; [reg1 HR Hfr|]);
                    split; [first [intros ?; exfalso; lia | intros _; reg1 HR Hfr]|];
                    split; [first [intros ?; exfalso; lia | intros _; repeat split; reg1 HR Hfr]|];
                    fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-F5C" g end;
            let t := type of HR in idtac "HRVAL" t; fail ]
  end.

Lemma f5cA : forall regs m1 m X lst,
  DI m1 m X -> AF m -> SPLA m ->
  getr regs 9 = zw S -> getr regs 23 = zw strm -> getr regs 25 = zw 2147450880 -> getr regs 2 = zw SP
  -> getr regs 22 = zw lst ->
  0 <= lst <= 1 -> 0 <= ds_pending X < 2 ^ 31 -> 0 <= cs_avail_out (ds_strm X) < 2 ^ 32 -> 0 <= ds_pending_out X <= PBL ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x1154)) : word) m s6a_rom) (mkst R (f5c_pc X) m s6a_rom)
    /\ getr R 2 = zw SP /\ getr R 22 = zw lst /\ getr R 9 = zw S
    /\ (fp_len X = 0 -> getr R 26 = getr regs 26)
    /\ (fp_len X <> 0 ->
        getr R 10 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) /\ getr R 11 = zw (PB + ds_pending_out X)
        /\ getr R 12 = zw (fp_len X) /\ getr R 19 = zw (fp_len X)
        /\ getr R 1 = ((waddr! (AddrA.f_deflate_stored + 0x11cc)) : word)
        /\ getr R 23 = zw strm
        /\ getr R 21 = zw (S + 32) /\ getr R 25 = zw ((S + 32) / 2 ^ 3 + 2147450880)
        /\ getr R 18 = zw (S + 40) /\ getr R 20 = zw ((S + 40) / 2 ^ 3 + 2147450880)
        /\ getr R 8 = zw (strm + 32) /\ getr R 24 = zw ((strm + 32) / 2 ^ 3 + 2147450880)
        /\ getr R 26 = zw 2147450880)
    /\ (forall r : reg, reg_in r F5C_CLOB = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X lst HDI HAF HSPL P9 P23 P25 P2 P22 Hlst Hpd Hav Hpo.
  open_m2 HDI HAF HSPL. pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24.
  unfold cell in C40, C32, Z32, Z24.
  destruct (DStA6a_5.fp_len_equaA X ltac:(lia) ltac:(lia)) as (Efl & Hfl1 & Hfl2).
  unfold f5c_pc. rewrite Efl in *.
  (* the code compares pending <u avail_out (`+0x1184 bltu s3,a0`): taken keeps pending, else len = avail_out *)
  Local Ltac f5c_cases X lst dirs0 dirs1 :=
    lazymatch goal with |- context [if ?c =? 0 then _ else _] =>
      destruct (Z.eqb_spec c 0);
      [ f5c_run X lst dirs0 [RVal (ELit 0); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat)]
      | f5c_run X lst dirs1
          [RVal (ELit 0); RVal (ELit 0); RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 2147450880); RVal (ELit 0);
           RVal (ELit 0); RVal (EVar 39%nat); RVal (EVar 40%nat)] ];
      lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F5C" g; fail end;
      f5c_fin
    end.
  destruct (Z.ltb_spec (cs_avail_out (ds_strm X)) (ds_pending X)) as [Hlt|Hge]; cbv beta iota.
  - (* len = avail_out: pending <u avail_out fails *)
    pose proof (DStA6a_5.zext32_smallA (cs_avail_out (ds_strm X)) ltac:(lia)) as Hzx.
    f5c_cases X lst [false; false; false; true] [false; false; false; false; false; false].
  - destruct (Z.eqb_spec (ds_pending X) (cs_avail_out (ds_strm X))) as [Heq|Hne].
    + (* pending = avail_out: the compare fails, len = avail_out = pending *)
      pose proof (DStA6a_5.zext32_smallA (cs_avail_out (ds_strm X)) ltac:(lia)) as Hzx.
      f5c_cases X lst [false; false; false; true] [false; false; false; false; false; false].
    + (* pending < avail_out: the compare holds, len = pending *)
      f5c_cases X lst [false; false; true; true] [false; false; true; false; false; false].
Qed.

(** * zlib 1.4: +0x11cc: __asan_memcpy's return: next_out, pending_out, total_out, avail_out, pending (and pending_out
    again when the buffer empties, `+0x1230 bne`); s10 := S + 5928 again (`+0x1208 ld s10,80(sp)`); on to +0x125c *)
Definition fin_tower (M0 : word -> option byte) (X : deflate_state) (len : Z) : word -> option byte :=
  let olen := Z.of_nat (length (cs_out_rev (ds_strm X))) in
  let M1 := wbytes M0 (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + len)) in
  let M2 := wbytes M1 (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X + len)) in
  let M3 := wbytes M2 (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X) + len)) in
  let M4 := wbytes M3 (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X) - len)) in
  let M5 := wbytes M4 (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X - len)) in
  if ds_pending X - len =? 0 then wbytes M5 (zw (S + 32)) (Z_to_le_bytes 8 PB) else M5.

Local Ltac f5d_run len lst X dirs rds :=
  run_genv [(23, EVar 35%nat); (21, EAdd (EVar 32%nat) (ELit 32)); (19, EVar 36%nat);
            (18, EAdd (EVar 32%nat) (ELit 40)); (20, EAdd (EShr (EAdd (EVar 32%nat) (ELit 40)) 3) (ELit 2147450880));
            (8, EAdd (EVar 35%nat) (ELit 32)); (24, EAdd (EShr (EAdd (EVar 35%nat) (ELit 32)) 3) (ELit 2147450880));
            (26, ELit 2147450880); (25, EAdd (EShr (EAdd (EVar 32%nat) (ELit 32)) 3) (ELit 2147450880));
            (9, EVar 32%nat); (22, EVar 43%nat); (2, EVar 33%nat)]
    60%nat dirs rds
    [(36%nat, 2 ^ 31); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 32); (40%nat, 2 ^ 64); (41%nat, 2 ^ 31);
     (42%nat, 2 ^ 63); (43%nat, 2)]
    [len; OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))); PB + ds_pending_out X; cs_avail_out (ds_strm X);
     cs_total_out (ds_strm X); ds_pending X; PB; lst];
  try solve [spill_rd].

Lemma f5dA : forall regs m1 M0 X len lst,
  DI m1 M0 X -> AF M0 -> SPLA M0 ->
  getr regs 23 = zw strm -> getr regs 21 = zw (S + 32) -> getr regs 19 = zw len -> getr regs 18 = zw (S + 40)
  -> getr regs 20 = zw ((S + 40) / 2 ^ 3 + 2147450880) -> getr regs 8 = zw (strm + 32)
  -> getr regs 24 = zw ((strm + 32) / 2 ^ 3 + 2147450880) -> getr regs 26 = zw 2147450880
  -> getr regs 25 = zw ((S + 32) / 2 ^ 3 + 2147450880) -> getr regs 9 = zw S -> getr regs 22 = zw lst
  -> getr regs 2 = zw SP ->
  0 < len <= ds_pending X -> ds_pending X < 2 ^ 31 -> len <= cs_avail_out (ds_strm X) < 2 ^ 32 ->
  0 <= ds_pending_out X -> ds_pending_out X + len <= PBL -> 0 <= cs_total_out (ds_strm X) < 2 ^ 64 -> 0 <= lst <= 1 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x11cc)) : word) M0 s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0x125c)) : word) (fin_tower M0 X len) s6a_rom)
    /\ getr R 22 = zw lst /\ getr R 2 = zw SP /\ getr R 26 = zw (S + 5928) /\ K34A regs R.
Proof.
  intros regs m1 M0 X len lst HDI HAF HSPL P23 P21 P19 P18 P20 P8 P24 P26 P25 P9 P22 P2
         Hlen Hpd Hav Hpo0 Hpo1 Htot Hlst.
  open_m2 HDI HAF HSPL. pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  pose proof (ds6a_pending _ _ _ _ Hsc) as C40. pose proof (ds6a_pending_out _ _ _ _ Hsc) as C32.
  pose proof (ds6a_pending_buf _ _ _ _ Hsc) as C16.
  pose proof (zsl_avail_out s6a_segs _ _ _ _ _ Zs) as Z32. pose proof (zsl_next_out s6a_segs _ _ _ _ _ Zs) as Z24.
  pose proof (zsl_total_out s6a_segs _ _ _ _ _ Zs) as Z40.
  unfold cell in C40, C32, C16, Z32, Z24, Z40.
  unfold fin_tower.
  destruct (Z.eqb_spec (ds_pending X - len) 0) as [Hz|Hnz].
  - f5d_run len lst X [false; false; false; false; false; false]
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0);
       RVal (EAdd (EVar 32%nat) (ELit 5928)); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 41%nat);
       RVal (ELit 2147450880); RVal (ELit 0); RVal (ELit 0); RVal (EVar 42%nat)].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F5D1" g; fail end.
    clear_aparts. rewrite ?DStA6a_6.le_bytes_sx32A in Hms.
    first [ solve [ exists R; split; [exact Hms|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
                    split; [reg1 HR Hfr | k34A_chain] ]
          | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-F5D1-MS" g end;
            match goal with |- ?g => idtac "FIN-F5D1" g end; fail ].
  - f5d_run len lst X [false; false; false; true]
      [RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (ELit 0); RVal (EVar 40%nat); RVal (ELit 0);
       RVal (EAdd (EVar 32%nat) (ELit 5928)); RVal (EVar 39%nat); RVal (ELit 0); RVal (EVar 41%nat)].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F5D2" g; fail end.
    clear_aparts. rewrite ?DStA6a_6.le_bytes_sx32A in Hms.
    first [ solve [ exists R; split; [exact Hms|]; split; [reg1 HR Hfr|]; split; [reg1 HR Hfr|];
                    split; [reg1 HR Hfr | k34A_chain] ]
          | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-F5D2-MS" g end;
            match goal with |- ?g => idtac "FIN-F5D2" g end; fail ].
Qed.

(** * zlib 1.4: +0x125c: last ? (a0 = finish_started (2), bi_used := 8 (`+0x1280 sw`)) : a0 = need_more (0)
    (`+0x1288`); on to the epilogue +0x128c *)
Definition f5e_mem (m : word -> option byte) (lst : Z) : word -> option byte :=
  if lst =? 0 then m else wbytes m (zw (S + 5944)) (Z_to_le_bytes 4 8).

Lemma f5eA : forall regs m1 m X lst,
  DI m1 m X -> AF m -> SPLA m -> getr regs 22 = zw lst -> getr regs 26 = zw (S + 5928) -> getr regs 2 = zw SP ->
  0 <= lst <= 1 ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x125c)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0x128c)) : word) (f5e_mem m lst) s6a_rom)
    /\ getr R 10 = zw (2 * lst) /\ getr R 2 = zw SP
    /\ (forall r : reg, reg_in r [10; 11; 12; 25]%bv = false -> getr R r = getr regs r).
Proof.
  intros regs m1 m X lst HDI HAF HSPL P22 P26 P2 Hlst. open_m2 HDI HAF HSPL. unfold f5e_mem.
  assert (E : lst = 0 \/ lst = 1) by lia.
  destruct E as [E|E]; subst lst; cbv beta iota; cbn [Z.eqb Pos.eqb].
  - run_genv [(22, ELit 0); (26, EAdd (EVar 32%nat) (ELit 5928)); (2, EVar 33%nat)] 6%nat [true]
      (@nil (option expr)) (@nil (nat * Z)) (@nil Z).
    all: try solve [spill_rd].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F5E0" g; fail end.
    clear_aparts.
    first [ solve [ exists R; split; [exact Hms|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with |- ?g => idtac "FIN-F5E0" g end; fail ].
  - run_genv [(22, ELit 1); (26, EAdd (EVar 32%nat) (ELit 5928)); (2, EVar 33%nat)] 12%nat [false; false]
      [RVal (ELit 2147450880); RVal (ELit 0)] (@nil (nat * Z)) (@nil Z).
    all: try solve [spill_rd].
    all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-F5E1" g; fail end.
    clear_aparts.
    first [ solve [ exists R; split; [exact Hms|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
          | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-F5E1-MS" g end;
            match goal with |- ?g => idtac "FIN-F5E1" g end; fail ].
Qed.

(** * the epilogue: +0x128c restores ra and s0 - s11 from the frame (SP + 312 .. 216) and returns (zlib 1.4) *)
(* the stops with the restored ra (EVar 36) as an even return address too *)
Definition dsCAe : cfg := CFG [] [] [EVar 1%nat; EVar 36%nat] (c_stops dsCAv) [].

Local Ltac run_gene pins fuel dirs rds vbx pvx :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dsVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: strm :: pvx) in
  let C := eval vm_compute in dsCAe in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs C fuel dirs rdv pinsv vb NoRegions pv NoVals F0 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.

Lemma epiA : forall regs (regs0 : bvmap 5 word) m (r : word),
  FRMSA m regs0 -> getr regs 2 = zw SP -> getr regs0 1 = r -> ret_ok r ->
  exists R,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x128c)) : word) m s6a_rom) (mkst R r m s6a_rom)
    /\ getr R 2 = zw sp /\ getr R 1 = r
    /\ getr R 8 = getr regs0 8 /\ getr R 9 = getr regs0 9 /\ getr R 18 = getr regs0 18 /\ getr R 19 = getr regs0 19
    /\ getr R 20 = getr regs0 20 /\ getr R 21 = getr regs0 21 /\ getr R 22 = getr regs0 22 /\ getr R 23 = getr regs0 23
    /\ getr R 24 = getr regs0 24 /\ getr R 25 = getr regs0 25 /\ getr R 26 = getr regs0 26 /\ getr R 27 = getr regs0 27
    /\ (forall r' : reg, reg_in r' [1; 2; 8; 9; 18; 19; 20; 21; 22; 23; 24; 25; 26; 27]%bv = false -> getr R r' = getr regs r').
Proof.
  intros regs regs0 m r (C1 & C8 & C9 & C18 & C19 & C20 & C21 & C22 & C23 & C24 & C25 & C26 & C27) P2 P1 Hret.
  rewrite P1 in C1.
  unfold cell in C1, C8, C9, C18, C19, C20, C21, C22, C23, C24, C25, C26, C27.
  pose proof (u64_range r) as U1. pose proof (u64_range (getr regs0 8)) as U8. pose proof (u64_range (getr regs0 9)) as U9.
  pose proof (u64_range (getr regs0 18)) as U18. pose proof (u64_range (getr regs0 19)) as U19.
  pose proof (u64_range (getr regs0 20)) as U20. pose proof (u64_range (getr regs0 21)) as U21.
  pose proof (u64_range (getr regs0 22)) as U22. pose proof (u64_range (getr regs0 23)) as U23.
  pose proof (u64_range (getr regs0 24)) as U24. pose proof (u64_range (getr regs0 25)) as U25.
  pose proof (u64_range (getr regs0 26)) as U26. pose proof (u64_range (getr regs0 27)) as U27.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp0 & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. unfold HIGHMEM_LO, DSTORED_FRAME6a in HHI.
  pose proof (dsh_flush _ _ _ _ _ _ _ _ _ _ _ HH) as Hfl.
  run_gene [(2, EVar 33%nat)] 30%nat NoDirs
    [RVal (EVar 36); RVal (EVar 37); RVal (EVar 38); RVal (EVar 39); RVal (EVar 40); RVal (EVar 41); RVal (EVar 42);
     RVal (EVar 43); RVal (EVar 44); RVal (EVar 45); RVal (EVar 46); RVal (EVar 47); RVal (EVar 48)]
    [(36%nat, 2 ^ 64); (37%nat, 2 ^ 64); (38%nat, 2 ^ 64); (39%nat, 2 ^ 64); (40%nat, 2 ^ 64); (41%nat, 2 ^ 64);
     (42%nat, 2 ^ 64); (43%nat, 2 ^ 64); (44%nat, 2 ^ 64); (45%nat, 2 ^ 64); (46%nat, 2 ^ 64); (47%nat, 2 ^ 64);
     (48%nat, 2 ^ 64)]
    [bv_unsigned r; bv_unsigned (getr regs0 8); bv_unsigned (getr regs0 9); bv_unsigned (getr regs0 18);
     bv_unsigned (getr regs0 19); bv_unsigned (getr regs0 20); bv_unsigned (getr regs0 21); bv_unsigned (getr regs0 22);
     bv_unsigned (getr regs0 23); bv_unsigned (getr regs0 24); bv_unsigned (getr regs0 25); bv_unsigned (getr regs0 26);
     bv_unsigned (getr regs0 27)].
  all: lazymatch goal with H : mstepsF _ _ _ _ |- _ => idtac | |- ?g => idtac "SIDE-EPI" g; fail end.
  first [ solve [ exists R; split; [exact Hms|]; repeat (split; [reg1 HR Hfr|]); fr_weak Hfr ]
        | match goal with H : mstepsF _ _ _ ?g |- _ => idtac "FIN-EPI-MS" g end;
          match goal with |- ?g => idtac "FIN-EPI" g end; fail ].
Qed.

(** * The stored block's tail: +0x1110 -> +0x125c, against block_start += len and the model's flush_pending
    (DStA6a_6.fp1A on this inline copy). zlib 1.4 (mmap-port           ): len in s0, last in s6; the last test and
    the return value are DStA6a_V.f5eA's, from +0x125c *)
Theorem f5A : forall regs (regs0 : bvmap 5 word) m1 m Y len lst,
  DI m1 m Y -> AF m -> SPLA m -> FRMSA m regs0 ->
  getr regs 9 = zw S -> getr regs 25 = zw 2147450880 -> getr regs 23 = zw (S / 2 ^ 3 + 2147450880)
  -> getr regs 2 = zw SP -> getr regs 8 = zw len -> getr regs 22 = zw lst -> getr regs 26 = zw (S + 5928) ->
  0 <= ds_block_start Y -> 0 <= len -> ds_block_start Y + len < 2 ^ 31 -> 0 <= lst <= 1 ->
  DStA6a_6.fp1_pre ds (set_block_start Y (ds_block_start Y + len)) ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x1110)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0x125c)) : word) M s6a_rom)
    /\ DI m1 M (flush_pending (set_block_start Y (ds_block_start Y + len))) /\ AF M /\ SPLA M /\ FRMSA M regs0
    /\ getr R 22 = zw lst /\ getr R 2 = zw SP /\ getr R 26 = zw (S + 5928) /\ K34A regs R.
Proof.
  intros regs regs0 m1 m Y len lst HDI HAF HSPL HFRM Q9 Q25 Q23 Q2 P8 P22 Q26 Hbs0 Hlen0 Hbs1 Hlst
         (HBI & Hp1 & Hp31 & Hpo0 & Hpo1 & Hav & Htot).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (wf_lbs _ HWF) as Wlbs. unfold HIGHMEM_LO, DSTORED_FRAME6a, DSTORED_FR6a in *.
  (* block_start += len, to the _tr_flush_bits call *)
  destruct (f5aA regs m1 m Y len lst HDI HAF HSPL Q9 Q25 Q23 Q2 P8 P22 ltac:(lia) ltac:(lia) Hlst)
    as (R1 & Hms1 & A10 & A1 & A9 & A23 & Hfr1).
  set (M1 := wbytes m (zw (S + 152)) (Z_to_le_bytes 8 (ds_block_start Y + len))) in *.
  set (Y1 := set_block_start Y (ds_block_start Y + len)) in *.
  assert (HDI1 : DI m1 M1 Y1)
    by (apply (DeflKit6a.DI_st_block_start _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI | reflexivity]).
  assert (T1 : DStA6a_4.TOPA sp m M1) by (subst M1; s_post; exact (DStA6a_4.TOPA_refl sp m)).
  assert (HAF1 : AF M1) by (subst M1; s_post; exact HAF).
  pose proof (SPLA_top _ _ HSPL T1) as HSPL1. pose proof (FRMSA_top _ _ regs0 HFRM T1) as HFRM1.
  (* _tr_flush_bits *)
  destruct (call_bits6aF ROM mem S p zp ds flush ra sp K FR RNG HA HF TFBITS R1 m1 M1 Y1
              ((waddr! (AddrA.f_deflate_stored + 0x1154)) : word) SP
              HDI1 HAF1 ltac:(apply ret_ok_even; reflexivity) HBI ltac:(lia)
              ltac:(unfold FB_FRAME6a, DSTORED_FRAME6a, DSTORED_FR6a; lia) A10 A1
              ltac:(rewrite (Hfr1 2%bv eq_refl); exact Q2))
    as (R2 & M2 & Hms2 & HDI2 & HAF2 & Hfr2 & Hag2).
  assert (T2 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M1 a w v -> cell s6a_segs M2 a w v).
  { apply (top_agreeV _ _ _ Hag2). apartF 0%nat 1%nat A01. apartF 0%nat 5%nat A05.
    unfold Fbits6a, FB_FRAME6a, ds6_SIZE, DSTORED_FRAME6a in *. intros x [Hx|[Hx|[Hx|[]]]]; cbn in Hx; lia. }
  assert (HSPL2 : SPLA M2) by exact (SPLA_top M1 M2 HSPL1 T2).
  assert (HFRM2 : FRMSA M2 regs0) by exact (FRMSA_top M1 M2 regs0 HFRM1 T2).
  set (X1 := tr_flush_bits Y1) in *.
  pose proof (DStA6a_5.fp_len_equaA X1 ltac:(lia) ltac:(lia)) as (_ & Gfl1 & Gfl2).
  (* the return, to the __asan_memcpy call or to +0x125c *)
  destruct (f5cA R2 m1 M2 X1 lst HDI2 HAF2 HSPL2
              ltac:(rewrite (Hfr2 9%bv eq_refl); exact A9) ltac:(rewrite (Hfr2 23%bv eq_refl); exact A23)
              ltac:(rewrite (Hfr2 25%bv eq_refl), (Hfr1 25%bv eq_refl); exact Q25)
              ltac:(rewrite (Hfr2 2%bv eq_refl), (Hfr1 2%bv eq_refl); exact Q2)
              ltac:(rewrite (Hfr2 22%bv eq_refl), (Hfr1 22%bv eq_refl); exact P22)
              Hlst ltac:(lia) ltac:(lia) ltac:(lia))
    as (R3 & Hms3 & B2 & B22 & B9 & Bz & Bnz & Hfr3).
  rewrite DeflM.flush_pending_eq. cbv zeta. fold X1. unfold f5c_pc in Hms3.
  destruct (fp_len X1 =? 0) eqn:Efl.
  - (* nothing to copy *)
    apply Z.eqb_eq in Efl.
    exists R3, M2. split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HDI2|]. split; [exact HAF2|]. split; [exact HSPL2|]. split; [exact HFRM2|].
    split; [exact B22|]. split; [exact B2|].
    split; [rewrite (Bz Efl), (Hfr2 26%bv eq_refl), (Hfr1 26%bv eq_refl); exact Q26 | k34A_chain].
  - apply Z.eqb_neq in Efl.
    destruct (Bnz Efl) as (B10 & B11 & B12 & B19 & B1 & B23 & B21 & B25 & B18 & B20 & B8 & B24 & B26).
    remember (Z.to_nat (fp_len X1)) as n eqn:En. assert (EL : fp_len X1 = Z.of_nat n) by lia. rewrite EL in *.
    (* __asan_memcpy(next_out, pending_out, len) *)
    destruct (call_amc6aF ROM mem S p zp ds flush ra sp K FR RNG HA HF AMEMCPY R3 m1 M2 X1 n
                ((waddr! (AddrA.f_deflate_stored + 0x11cc)) : word) SP
                HDI2 HAF2 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold AM_STK, DSTORED_FRAME6a, DSTORED_FR6a; lia)
                B1 B2 B10 B11 B12)
      as (R4 & M3' & Hms4 & Hag4 & C10 & C2 & Hfr4 & HGR4).
    set (olen := Z.of_nat (length (cs_out_rev (ds_strm X1)))) in *.
    set (bs := fbytes (arr_get (ds_pending_buf X1)) (ds_pending_out X1) n) in *.
    set (M3o := wbytes M2 (zw (OUTB + olen)) bs) in *.
    assert (LB : Z.of_nat (length bs) = Z.of_nat n) by (subst bs; rewrite fbytes_length; reflexivity).
    pose proof HDI2 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC3) & _).
    pose proof HC3 as (_ & _ & _ & _ & Eout & Hao & Hol).
    apartF 0%nat 7%nat A07. apartF 0%nat 1%nat A01. apartF 0%nat 6%nat A06. apartF 1%nat 6%nat A16.
    unfold DSTORED_FRAME6a, DSTORED_FR6a in *.
    assert (HDI3o : DI M3o M3o X1).
    { apply (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 bs HDI2). lia. }
    assert (HAF3o : AF M3o).
    { apply (AF_wbytes_out _ _ _ _ _ _ _ _ _ _ _ HA M2 (OUTB + olen) bs HAF2); lia. }
    assert (WIN : forall x, in_franges [(SP - AM_STK, AM_STK)] x -> sp - K <= x < sp - FR)
      by (intros x [Hx|[]]; unfold AM_STK, DSTORED_FRAME6a, DSTORED_FR6a in *; lia).
    assert (HG3 : forall x, M3o x <> None -> M3' x <> None).
    { intros x Hx. destruct (in_franges_dec [(SP - AM_STK, AM_STK)] (bv_unsigned x)) as [Hin|Hout].
      - apply HGR4. subst M3o. cbn in Hin. unfold AM_STK in Hin.
        rewrite (wbytes_inside M2 (OUTB + olen) bs x) in Hx; [exact Hx | lia | lia | lia].
      - rewrite (Hag4 x Hout). exact Hx. }
    assert (HDI3' : DI M3o M3' X1).
    { apply (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA M3o M3o M3' X1 _ HDI3o Hag4 WIN); [| exact HG3].
      pose proof HDI3o as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF3 & _) & _) & _).
      unfold DSTORED_FRAME6a, DSTORED_FR6a in MF3.
      intros x [Hin|[]]. apply MF3. unfold AM_STK in Hin. lia. }
    assert (HAF3' : AF M3').
    { apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA _ (ds_strm X1) M3o M3' HAF3o Hag4); [| lia].
      intros x Hx. specialize (WIN x Hx). unfold DeflKit6a.GDo. cbn [in_franges].
      unfold DSTORED_FRAME6a, DSTORED_FR6a in *. left. lia. }
    assert (T3 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs M2 a w v -> cell s6a_segs M3' a w v).
    { intros a w v Ha0 Ha1 Hc.
      apply (top_agreeV _ _ _ Hag4); [intros x [Hx|[]]; cbn in Hx; unfold AM_STK in Hx; lia | lia | lia |].
      subst M3o. apply cell_write_other; [exact Hc | lia | lia | lia | lia | lia]. }
    assert (HSPL3' : SPLA M3') by exact (SPLA_top M2 M3' HSPL2 T3).
    (* the copy's tail *)
    destruct (f5dA R4 M3o M3' X1 (Z.of_nat n) lst HDI3' HAF3' HSPL3'
                ltac:(rewrite (Hfr4 23%bv eq_refl); exact B23) ltac:(rewrite (Hfr4 21%bv eq_refl); exact B21)
                ltac:(rewrite (Hfr4 19%bv eq_refl); exact B19) ltac:(rewrite (Hfr4 18%bv eq_refl); exact B18)
                ltac:(rewrite (Hfr4 20%bv eq_refl); exact B20) ltac:(rewrite (Hfr4 8%bv eq_refl); exact B8)
                ltac:(rewrite (Hfr4 24%bv eq_refl); exact B24) ltac:(rewrite (Hfr4 26%bv eq_refl); exact B26)
                ltac:(rewrite (Hfr4 25%bv eq_refl); exact B25)
                ltac:(rewrite (Hfr4 9%bv eq_refl); exact B9)
                ltac:(rewrite (Hfr4 22%bv eq_refl); exact B22) C2
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) Hlst)
      as (R5 & Hms5 & E22 & E2 & E26 & K5).
    (* the final memory: fp_finish's tower over memcpy's write, carried across the window and reordered *)
    pose proof (fp_finish _ _ _ _ _ _ _ _ _ _ _ HH m1 M2 X1 n (cs_total_out (ds_strm X1) + Z.of_nat n) HDI2
                  ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(reflexivity)) as HD6.
    cbv zeta in HD6.
    set (TU := fun B : word -> option byte =>
      wbytes (wbytes (wbytes (wbytes (wbytes B (zw (strm + 24)) (Z_to_le_bytes 8 (OUTB + olen + Z.of_nat n)))
                (zw (strm + 32)) (Z_to_le_bytes 4 (cs_avail_out (ds_strm X1) - Z.of_nat n)))
                (zw (strm + 40)) (Z_to_le_bytes 8 (cs_total_out (ds_strm X1) + Z.of_nat n)))
                (zw (S + 32)) (Z_to_le_bytes 8 (PB + ds_pending_out X1 + Z.of_nat n)))
                (zw (S + 40)) (Z_to_le_bytes 8 (ds_pending X1 - Z.of_nat n))).
    set (TC := fun B : word -> option byte =>
      if ds_pending X1 - Z.of_nat n =? 0 then wbytes B (zw (S + 32)) (Z_to_le_bytes 8 PB) else B).
    assert (HD6' : DI m1 (TC (TU M3o)) (fp_tail X1 (Z.of_nat n))) by exact HD6.
    assert (AGU : agree_out [(SP - AM_STK, AM_STK)] (TC (TU M3o)) (TC (TU M3'))).
    { unfold TC, TU. destruct (_ =? 0); repeat apply FlushPendF6a.agree_out_wbytes2; exact Hag4. }
    assert (GRU : forall x, TC (TU M3o) x <> None -> TC (TU M3') x <> None).
    { unfold TC, TU. destruct (_ =? 0); repeat apply FlushPendF6a.grows_wbytes2; exact HG3. }
    assert (MFU : forall x : word, in_franges [(SP - AM_STK, AM_STK)] (bv_unsigned x) -> TC (TU M3o) x <> None).
    { pose proof HD6' as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MFu & _) & _) & _).
      unfold DSTORED_FRAME6a, DSTORED_FR6a in MFu.
      intros x [Hin|[]]. apply MFu. unfold AM_STK in Hin. lia. }
    pose proof (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA m1 _ _ _ _ HD6' AGU WIN MFU GRU) as HDu.
    assert (EQT : forall x, fin_tower M3' X1 (Z.of_nat n) x = TC (TU M3') x).
    { intros x. unfold fin_tower, TC, TU. cbv zeta. fold olen.
      destruct (_ =? 0).
      - apply FlushPendF6a.wbytes_local. apply FlushPendF6a.wbytes_local.
        apply FlushPendF6a.wbytes_perm3; rewrite ?length_Z_to_le_bytes; cbn; lia.
      - apply FlushPendF6a.wbytes_local. apply FlushPendF6a.wbytes_perm3; rewrite ?length_Z_to_le_bytes; cbn; lia. }
    pose proof (DI_extV m1 _ _ _ HDu EQT) as HDI5.
    assert (AGT : agree_out [(strm, 112); (S, 5968)] M3' (fin_tower M3' X1 (Z.of_nat n))).
    { unfold fin_tower. cbv zeta. destruct (_ =? 0);
        repeat (apply agree_out_wbytes;
                [ | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
                  | rewrite ?length_Z_to_le_bytes; cbn;
                    first [ apply sub_franges_here; lia | apply sub_franges_later; apply sub_franges_here; lia ] ]);
        apply agree_out_refl. }
    assert (HAF5 : AF (fin_tower M3' X1 (Z.of_nat n))).
    { pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & _ & AS6 & _).
      unfold amem_rng, SHB, HIGHMEM_LO, ds6_SIZE, zsl_SIZE in AS1, AS6.
      apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ M3' _ HAF3' AGT).
      - intros x [Hx|[Hx|[]]]; unfold SHB, HIGHMEM_LO; lia.
      - intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi]. unfold ZRF. cbn [in_franges].
        destruct Hx as [Hx|[Hx|[]]]; [do 6 right; left | right; left]; unfold ds6_SIZE, zsl_SIZE; lia. }
    assert (T5 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp ->
                 cell s6a_segs M2 a w v -> cell s6a_segs (fin_tower M3' X1 (Z.of_nat n)) a w v).
    { intros a w v Ha0 Ha1 Hc. apply (top_agreeV _ _ _ AGT); [| lia | lia | exact (T3 a w v Ha0 Ha1 Hc)].
      intros x [Hx|[Hx|[]]]; cbn in Hx; lia. }
    exists R5, (fin_tower M3' X1 (Z.of_nat n)). split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
    split; [exact HDI5|]. split; [exact HAF5|].
    split; [exact (SPLA_top M2 _ HSPL2 T5)|]. split; [exact (FRMSA_top M2 _ regs0 HFRM2 T5)|].
    split; [exact E22|]. split; [exact E2|]. split; [exact E26 | k34A_chain].
Qed.

End Walk.
End FXG.
