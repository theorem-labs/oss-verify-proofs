(*            (shared C5               , rules               ):                            ,                 11-15 text                     (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(*                         (claim                , row            ; planner               's written          ): the     
   DONOR route. Donor                                                           43fb41f08cecc66c84ecb975056c2b9c (0 replay
   lines; its 34 statement sentences equal        's,                                ; AddrA 7817ecab),           port_r4 +
             , retarget_r5 (no literal changed). Edits beyond the tools, as the family's DStA6a_2 (             ):
   RETARGET (one value): FRi is r2 DeflKitF6a's image range, rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) (11-15:
   the literals 65536        ); the zify division flag Ltac is #[local] (                  ). *)
(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the used part as one piece: +0x914 -> +0xbf8 against the model's deflate_stored_used (used == 0 / used >= w_size / the plain copy / the slide then the copy), composed from DStA6a_I / _J / _K's blocks, DeflStWinF6a's window copies and DStA6a_L's copy_runA (used_runA). U: DeflStored6u_5.used_run. Kit: DStA6a_1's (               ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DStA6a_M () := KReplay.lz_vm "##RKI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00C4ELinuxProcessSemantics5Riscv7Prelude5bvmap!uIG1C<!u#T4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DStA6a_1?DSTORED_FRAME6a!t'p<!t',!t$i:!u~&A6a4AF!t|r4SPLA!sxp5FRMSAC56Stdlib6ZArith6BinInt1Z3ltbC!{5r:ds_matches!}j>Z02!|x<4bool00!sF25Logic3and00!u&s;ds_strstart!t&s9ds_insertC8!t$T7CatExec6wbytesC9!shT2E1:SymEx2Expr2zw!x{=add!#4&:?!s<26BvBase=Z_to_le_!tl$K!x?;3nat!#6}-!sE71!xBtset!zG'!{Jtset!xC'!}en4:TOPA_trans!s~p9!s~$refl!s}oL=!s}$!zY%_SI!~L?0!xl<4list01I4!zU&9micromega:ZM!s1';!zj%!u#$!~x4!sr30K!sr56VarMap1t02I!sD?!sb75Tauto8GFormula04!sh6=Ring!t}+7!sQ'0C!su;5eKind!u@=uni!t\?4kind01K!tXL!sQ77EnvRing5PExpr02!stD3Op203!spE!sIF1K!uqA1!vX<8B!uJ&C!yI@CZ!sT$Checker_soundK!#9I62eq!t\?bool01I!s`;0!tTA=!tT0C!z9<4fi!tm/!|P61!#7_;2leC!tm78eq_ind_rI!#6x?0!t#<6of_natC!se;6length!#:v]D!sh%_!#9>/!#5Qo4TOPAK!#?1;!#GCq<DI_s!#8in<DeflStWinF6a=!t+%!#:s&!#7qn;AF!#7o'!wFp8SPLA_top!#:opFRMS!s}tJ6u3_memC>!szmM3FXG4Walk6e3_stA".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflStWinF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_I. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_J. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_K. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_L.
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


Local Abbreviation AI0 := (cs_avail_in (ds_strm ds)).
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Local Abbreviation call_amcww := (DeflStWinF6a.call_amcww6aF ROM mem S p zp ds flush ra sp K FR RNG HA HF AMEMCPY).
Local Abbreviation call_amciw := (DeflStWinF6a.call_amciw6aF ROM mem S p zp ds flush ra sp K FR RNG HA HF AMEMCPY).
Local Abbreviation DI_st_win_f := (DeflStWinF6a.DI_st_win_f ROM mem S p zp ds flush ra sp K FR HA).
Local Abbreviation DI_st_matches := (DeflStWinF6a.DI_st_matches ROM mem S p zp ds flush ra sp K FR HA).
Local Abbreviation SPLA_top := (DStA6a_4.SPLA_top S ds flush sp).
Local Abbreviation FRMSA_top := (DStA6a_4.FRMSA_top sp).
Local Abbreviation DI_eqst := (DeflKit6a.DI_eqst ROM mem S p zp ds sp K FR).
Local Abbreviation AF_wbytes_S := (DStA6a_L.AF_wbytes_S ROM mem S p zp ds flush ra sp HA).
Local Abbreviation TOPA_wbytes_S := (DStA6a_L.TOPA_wbytes_S ROM mem S p zp ds flush ra sp HA).
Local Abbreviation win_postA := (DStA6a_L.win_postA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation u9_postA := (DStA6a_L.u9_postA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation copy_runA := (DStA6a_L.copy_runA ROM mem S p zp ds flush ra sp RNG HA HF AMEMCPY).
Local Abbreviation u0A := (DStA6a_I.u0A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation uwA := (DStA6a_I.uwA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation unsA := (DStA6a_I.unsA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation uslA := (DStA6a_I.uslA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation u3A := (DStA6a_J.u3A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation u7A := (DStA6a_J.u7A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation u9A := (DStA6a_K.u9A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation suA := (DStA6a_I.suA ds).

Local Ltac kref := match goal with |- ?a = _ => exact_no_check (eq_refl a) end.

Local Ltac s_post :=
  repeat first [ apply AF_wbytes_S; [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia]
               | eapply DStA6a_4.TOPA_trans; [ | apply TOPA_wbytes_S; [lia | rewrite ?length_Z_to_le_bytes; cbn; lia]] ].

(** * the slide's matches / insert updates (U's e3_st) *)
Definition e3_stA (Z : deflate_state) : deflate_state :=
  let t := if ds_matches Z <? 2 then set_matches Z (ds_matches Z + 1) else Z in
  if ds_strstart t <? ds_insert t then set_insert t (ds_strstart t) else t.

Lemma e3_keepA : forall {A} (f : deflate_state -> A), (forall Z v, f (set_matches Z v) = f Z) -> (forall Z v, f (set_insert Z v) = f Z) ->
  forall Z, f (e3_stA Z) = f Z.
Proof.
  intros A f Hm Hi Z. unfold e3_stA. cbv zeta.
  destruct (ds_matches Z <? 2); destruct (_ <? _); rewrite ?Hi, ?Hm; reflexivity.
Qed.

Lemma e3_insA : forall Z, 0 <= ds_insert Z <= 2 * ws -> 0 <= ds_strstart Z -> 0 <= ds_insert (e3_stA Z) <= 2 * ws.
Proof.
  intros Z Hi Hs. unfold e3_stA. cbv zeta.
  destruct (ds_matches Z <? 2);
    [ destruct (Z.ltb_spec (ds_strstart (set_matches Z (ds_matches Z + 1))) (ds_insert (set_matches Z (ds_matches Z + 1))))
    | destruct (Z.ltb_spec (ds_strstart Z) (ds_insert Z)) ]; cbn [ds_strstart ds_insert set_matches set_insert] in *; lia.
Qed.

(* u3A's two conditional stores at the DI level *)
Lemma u3_postA : forall m1 m Z regs0,
  DI m1 m Z -> AF m -> SPLA m -> FRMSA m regs0 ->
  DI m1 (DStA6a_J.u3_mem S m Z) (e3_stA Z) /\ AF (DStA6a_J.u3_mem S m Z) /\ SPLA (DStA6a_J.u3_mem S m Z)
  /\ FRMSA (DStA6a_J.u3_mem S m Z) regs0.
Proof.
  ltac2:(KReplay.run1z (kr_t_DStA6a_M ()) [] "##p=p%1p%2p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1!s$'S16g002;Q10Q11Q!sA%S17O1pB1!t-$8Q18g002]S19g004=Q!t9$4iS1:!t0$!t$&;O1Q16O2g005NS1<p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006_S1=g008<S1>f3f2f1O<g009VS1?!s]:Q1=Q1>f3O8g00:jS1@!sO%!sF$5flush!sN$f4O5g00<<S1A!s7%5f3O3g00=OS1Bg00=lS1Cf5O1g00?GS1D!uG,O2S1Eg00?eS1FQ1Fg00@ES1GQ!uPH!tq&9Q1FQ18Q!t;$@`S1Hf7!t;$B<S1If7O1!vN$CVS1J!sQ%f0Q1Jf8g00DXS1Kg00E\S1Lp,1SQ!tm&!s%%:!s+-!s/%:Q1;!xC'M!xN,N!s1,OO2S1PO1S1Qg00F9S1Rg00G6S1SQ!s%'g00GU!sY,TQ1LQ1Cf7O1!tN$3!v8%UO2S1VO3S1Wf8n010!s#$2!zP%XQ1KQ!u&4:Q!tY/YO2S1ZO1S1[Q1RQ1TQ!v:%O2S1\O3Q1X!s|-101S1]!v?$9Q1BQ1H!s2%f0g00H4S1^f7Q!tb%_f7!t]3`O1S1aQ1IQ1`!w7&IPS1bQ1`Q1aO2Q1`!sY1O<Q1GQ!z=BQ1]O8!sN$!z<:Q1]O5Q!z8&Q1]f6O3O2O2O2f0!u;%f6O1Q1If6!um%c!uK$FQ!yzR:!yO-Q1Jf9Q1Q!vq'!x%$8!x%1dO2S1eO3S1fQ!wC/8!sE%gO3S1hQ1f!wF00S1i!w:'Q1bQ1^f8Q!sq%j!sc-kQ1j!vjXi!vjCi!vj/if7!vj,g00JkS1l!~@%8Q1W!v#$W!uS$\O3S1mQ!sD+!sF$g00LC!s7&O2S1ng00MZS1o!w;C!t`+ra!se$p,2HAf8Q1PQ1Vg00O5S1pg00OSS1qg00P3S1r!~N$P_S1sQ!s3&Q?Q1pf!vO$tg00Q]S1uQ1p!sB$R;S1vg00R_S1w!s;'SJS1xg00SiS1yQ1yg00TIS1zg00TiS1{Q!tD$UTQ1pQ13O2S1|g00V7S1}g00V^S1~!sA$|g00WAS20!s4$OO2O3S21O4g00WdS22O7g00XDQ!tH&Q1zO2S23g00Xff0f2g00YXS24!#5e$Z2S25!|]$ZR!s8&lf0f2O2Q25O3dg00[X!ti%\7f1O3O4S26i204__ffpB2120i218__varmap!s8$1i225__wit!s5$2i234__x1pB0123!st&US27f0Q1Lf0!u=$S28O2pB1123f0p,1SO1i247__arith!so$4S29g00]1S2:g00]OS2;Q1TQ2;Q27!|7$Pg00]nS2<f0O1O2Q!#6s6!#6v-!#6a'!#5''2=O2S2>O2i251n!u$$5S2?!w3$q!xk$Q!xs&Q1tQ!xb&Q1v!w6,xQ!xN$Q1zQ!xD$Q!x#%21Q!wz&DQ14O1S2@O2S2AO3Q1}!sJ&1|!sJ&2=!xF%BO4Q22O7Q23Q26!w5%!w%%!vx%!vp+!uw&28Q2@!un$f0!sk$S2C!vt3!vi%!vP+Q2<Q1TO1S2DO2Q2>O2eS2Eg00^NS2FQ17Q1V!y7$^nS2GQ1TQ1UO2O6O?O6S2HQ!}$Z!~;$ZQ1\!vx`|!vZ61Y!vZ%I!vZN!zG+YO2S2J!vQ9S2KQ2:Q!z23ZQ!z,+2>O2!yI'L!yIfIQ!y6'!xxUJ!xx%!xnCZQ!xf/MQ!xa&\O2Q!x\&!#=i%O6S2NO?O6g00`>S2O!#7R'mO3g00aPS2P!#;;RhQ1k!#9TIhO8S2Q!#9W@hO5S2R!#9Z+hf7O3S2SO2S2T!{'$akS2U!zoS!tQ%p,2HHf:Q1fQ!#;v'Q1Zg00cF!sx]Af:f9f8Q1dQ1Pf6Q24!xn$PO2OCS2V!s6'ZO2S2WOCQ2PQ2QQ2Tg00deS2X!}3Zf!}3$gQ!sgZf9Q1PQ1ef5Q29!{{-?Q2E!yY'e!yY,dO2O6O@S2YQ!|R0LQ!z0,g!z0/8!z0'ZO@!ui$RQ2Sg00f>S2[!xl9f9Q1hf4f0O8g00gTS2\!s>-7f3f0O6O4O4O4i261T!{m$6Q!#J'TmQ1bQ1_!|#,!z~Im!#ATBm!#AT-m!#E@+eQ2HQ!|}-WO3Q!|xUfQ1j!txJfO8S2]!t{AfO5S2^!t~,f!|x%_O2S2`O2Q2V!w}$]Q2`Q2Y!s2$^Q2_Q!x+?f!x+%Q!x#-f!x#1!wz\WQ1_!utJW!wnCW!wn/W!wn-i271bn0112701!#L`$!u#$7!u#S8!#Q$&c!#J,%7!#J,26!#J,/2a!#;8$b!#J&/!#KX$2cO3Q2b!#J#12d!#NG0^f6Q2aO2S2eO1S2fQ1IQ2e!#Ay$bQ2eQ2fO2Q2e!#J6V2d!vpB2d!vp-2df5!{`,!#Mfff9!v5$gO3S2gf9!#Ph12h!#M%,f8!#Lv+2i!#Rs2!ueJh!ueCh!ue/h!#Lu-!#LR0Jf8!#Ln'2jQ1nQ!#LL]ZQ1\Q2KQ!#=Z$!#3V,2j!#3VV2gQ2i!v/JgO8S2k!v2AgO5S2l!v5,g!#3V$mO2S2nO2Q!#=Ka!#<Q$!#=I&f6Q!#<:'kQ2n!#;L^ZQ1gf5!vx$!#:J&lQ2m!#5?>2g!#5?32g!#5?h2jQ1bf7!#::Q2j!zqCj!zq/j!#::/!yPQ9f8f7O<S2o!tgFf8O8S2p!ti?f8O5S2q!tk'f8f6O3S2rO2S2sO2S2tf5!w[$pQ2sf4!s1$qQ2rf3f2!w1%Q1GQ2oQ2tO2e!#7csf7Q1[Q2cO3!#]i32u!#7%&cQ1bf6!#7Y'f6!#3}Wu!x2Cu!x2/u!#6d,!ulg7!#dS'Q1Hf5O1Q1If5!#97$!#dD%Q1EQ1Jf6!#:j25!#:j0vO2O3!uz3S2w!#:z/!t$$O3Q2w!#b@12x!#b@4!tG$^f5Q2vO2f5!t$3yO1S2zQ1IQ2y!#;8'yQ2zO2Q2y!wRXx!wRCx!wR/xf4!#;8,!w>Rg00hkp,1Sf6f5O3S2{g00j?!v@$!t{I{!t{C{!t{/{!t{-i284HFRMpB0128i294HSPL!s4$9i2:3HAF!s3$:i2;3HDI!s3$;i2<5regs0!s5$<i2=1Z!s1$=i2>1m!s1$>i2?2m!#[w$?o").
Qed.

(** * used == 0: +0x934 -> +0xbd0 -> +0xc0c (zlib 1.4, mmap-port             the loop registers stay, the break flag s0
    rides through; high_water's address in s5 / s2) *)
Lemma used0_runA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> SPLA m -> FRMSA m regs0 -> HREGSA regs ->
  0 <= cs_avail_in (ds_strm X) <= AI0 -> AI0 < 2 ^ 32 -> suA X = 0 ->
  0 <= ds_high_water X < 2 ^ 63 -> 0 <= ds_strstart X < 2 ^ 31 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x934)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0xc0c)) : word) M s6a_rom)
    /\ DI m1 M (DStA6a_K.u9_st X) /\ AF M /\ SPLA M /\ FRMSA M regs0 /\ HREGSA R
    /\ getr R 11 = zw (ds_strstart X) /\ getr R 8 = getr regs 8
    /\ getr R 21 = zw (S + 5952) /\ getr R 18 = zw ((S + 5952) / 2 ^ 3 + 2147450880) /\ K34A regs R.
Proof.
  intros regs regs0 m1 m X HDI HAF HSPL HFRM HRG Hai HA0 Hu Hhw Hss.
  destruct (u0A regs m1 m X HDI HAF HSPL HRG Hai HA0 Hu) as (R1 & Hms1 & HRG1 & Hfr1).
  destruct (u9A R1 m1 m X HDI HAF HSPL HRG1 Hhw Hss) as (R2 & Hms2 & HRG2 & D11 & D21 & D18 & Hfr2).
  destruct (u9_postA m1 m X regs0 HDI HAF HSPL HFRM) as (HDI9 & HAF9 & HSPL9 & HFRM9).
  exists R2, (DStA6a_K.u9_mem S m X). split; [eapply mstepsF_trans; [exact Hms1 | exact Hms2]|].
  split; [exact HDI9|]. split; [exact HAF9|]. split; [exact HSPL9|]. split; [exact HFRM9|]. split; [exact HRG2|].
  split; [exact D11|]. split; [rewrite (Hfr2 8%bv eq_refl), (Hfr1 8%bv eq_refl); reflexivity|].
  split; [exact D21|]. split; [exact D18 | k34A_chain].
Qed.

(** * used >= w_size: +0x934 -> __asan_memcpy(window, next_in - w_size, w_size) -> +0xb6c -> +0xbd0 -> +0xc0c *)
Lemma usedw_runA : forall regs (regs0 : bvmap 5 word) m1 m X,
  DI m1 m X -> AF m -> SPLA m -> FRMSA m regs0 -> HREGSA regs ->
  0 <= cs_avail_in (ds_strm X) <= AI0 -> AI0 < 2 ^ 32 -> ws <= suA X ->
  ws <= cs_next_in (ds_strm X) <= arr_len (cs_input (ds_strm X)) ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm X)) -> 0 <= arr_get (cs_input (ds_strm X)) j < 256) ->
  0 <= ds_high_water X < 2 ^ 63 ->
  exists R M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x934)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0xc0c)) : word) M s6a_rom)
    /\ DI m1 M (DStA6a_K.u9_st (DStA6a_L.SBSA (DStA6a_L.UWSA X))) /\ AF M /\ SPLA M /\ FRMSA M regs0 /\ HREGSA R
    /\ getr R 11 = zw ws /\ getr R 8 = getr regs 8
    /\ getr R 21 = zw (S + 5952) /\ getr R 18 = zw ((S + 5952) / 2 ^ 3 + 2147450880) /\ K34A regs R.
Proof.
  intros regs regs0 m1 m X HDI HAF HSPL HFRM HRG Hai HA0 Hu Hni Hib Hhw.
  pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & _ & (Lw & _ & _ & Ein & _)) & (Ews & _ & _)).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  rewrite Ein in Hni, Hib.
  destruct (uwA regs m1 m X HDI HAF HSPL HRG Hai HA0 Hu ltac:(lia) ltac:(lia))
    as (R0 & Hms0 & HRG0 & B10 & B11 & B12 & B1 & Hfr0).
  set (M0 := wbytes m (zw (S + 5928)) (Z_to_le_bytes 4 2)) in *.
  assert (HDI0 : DI m1 M0 (set_matches X 2)) by (apply DI_st_matches; [exact HDI | reflexivity]).
  assert (T0 : DStA6a_4.TOPA sp m M0) by (subst M0; s_post; exact (DStA6a_4.TOPA_refl sp m)).
  assert (HAF0 : AF M0) by (subst M0; s_post; exact HAF).
  pose proof (SPLA_top _ _ HSPL T0) as HSPL0. pose proof (FRMSA_top _ _ regs0 HFRM T0) as HFRM0.
  pose proof HRG0 as (Q27 & Q25 & Q23 & Q9 & Q26 & Q24 & Q20 & Q2).
  (* __asan_memcpy(window, next_in - w_size, w_size) *)
  destruct (call_amciw R0 m1 M0 (set_matches X 2) 0 (cs_next_in (ds_strm X) - ws) (Z.to_nat ws)
              ((waddr! (AddrA.f_deflate_stored + 0xb6c)) : word) SP
              HDI0 HAF0 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
              ltac:(unfold AM_STK, DSTORED_FRAME6a, DSTORED_FR6a; lia) B1 Q2
              ltac:(rewrite B10, Z.add_0_r; reflexivity) ltac:(rewrite B11; f_equal; lia)
              ltac:(rewrite B12, Z2Nat.id by lia; reflexivity) ltac:(rewrite Z2Nat.id by lia; lia))
    as (R1 & M1 & Hms1 & Hag1 & C10 & C2 & Hfr1 & HG1).
  set (w' := arr_upd (ds_window X) 0 (arr_slice (cs_input (ds_strm X)) (cs_next_in (ds_strm X) - ws) ws)).
  assert (HDIw : DI m1 (wbytes M0 (zw (W + 0)) (fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm X) - ws) (Z.to_nat ws)))
                    (set_window (set_matches X 2) w')).
  { apply DI_st_win_f; [exact HDI0 | lia | lia | | | ].
    - intros j Hj. apply Hib. lia.
    - subst w'. rewrite arr_len_upd. reflexivity.
    - intros i Hi. subst w'. cbn [ds_window set_matches]. rewrite Ein, (DStA6a_L.upd_slice_getA (ds_window X)) by lia.
      rewrite Z2Nat.id by lia. reflexivity. }
  destruct (win_postA m1 M0 M1 (set_matches X 2) (set_window (set_matches X 2) w') 0 (fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm X) - ws) (Z.to_nat ws)) regs0 HDI0 HAF0 HSPL0 HFRM0 ltac:(lia)
              ltac:(rewrite fbytes_length, Z2Nat.id by lia; lia) HDIw Hag1 HG1)
    as (HDI1 & HAF1 & HSPL1 & HFRM1).
  assert (HRG1 : HREGSA R1).
  { unfold DStA6a_1.HREGSA. rewrite !Hfr1 by reflexivity. repeat split; assumption. }
  (* +0xb6c *)
  destruct (u7A R1 m1 M1 _ HDI1 HAF1 HSPL1 HRG1) as (R2 & Hms2 & HRG2 & Hfr2).
  set (Xw := set_window (set_matches X 2) w') in *.
  set (Y := set_block_start (set_insert (set_strstart Xw ws) ws) ws).
  assert (HDI2 : DI m1 (DStA6a_J.u7_mem S ds M1) Y).
  { unfold DStA6a_J.u7_mem.
    apply (DeflKit6a.DI_st_block_start _ _ _ _ _ _ _ _ _ _ _ HH); [| reflexivity].
    apply (DeflKit6a.DI_st_insert _ _ _ _ _ _ _ _ _ _ _ HH); [| reflexivity].
    apply (DeflKit6a.DI_st_strstart _ _ _ _ _ _ _ _ _ _ _ HH); [exact HDI1 | reflexivity]. }
  assert (HAF2 : AF (DStA6a_J.u7_mem S ds M1)) by (unfold DStA6a_J.u7_mem; s_post; exact HAF1).
  assert (T2 : DStA6a_4.TOPA sp M1 (DStA6a_J.u7_mem S ds M1)) by (unfold DStA6a_J.u7_mem; s_post; exact (DStA6a_4.TOPA_refl sp M1)).
  pose proof (SPLA_top _ _ HSPL1 T2) as HSPL2. pose proof (FRMSA_top _ _ regs0 HFRM1 T2) as HFRM2.
  (* +0xbd0 *)
  destruct (u9A R2 m1 _ Y HDI2 HAF2 HSPL2 HRG2 Hhw ltac:(change (0 <= ws < 2 ^ 31); lia))
    as (R3 & Hms3 & HRG3 & D11 & D21 & D18 & Hfr3).
  destruct (u9_postA m1 _ Y regs0 HDI2 HAF2 HSPL2 HFRM2) as (HDI9 & HAF9 & HSPL9 & HFRM9).
  exists R3, (DStA6a_K.u9_mem S (DStA6a_J.u7_mem S ds M1) Y). split.
  { eapply mstepsF_trans; [exact Hms0|]. eapply mstepsF_trans; [exact Hms1|].
    eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
  split.
  { eapply DI_eqst; [exact HDI9|]. f_equal. subst Y Xw w'. unfold DStA6a_L.SBSA, DStA6a_L.UWSA. rewrite <- Ews. kref. }
  split; [exact HAF9|]. split; [exact HSPL9|]. split; [exact HFRM9|]. split; [exact HRG3|].
  split; [exact D11|].
  split; [rewrite (Hfr3 8%bv eq_refl), (Hfr2 8%bv eq_refl), (Hfr1 8%bv eq_refl), (Hfr0 8%bv eq_refl); reflexivity|].
  split; [exact D21|]. split; [exact D18 | k34A_chain].
Qed.

End Walk.
End FXG.
