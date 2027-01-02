(*                     (claim               ;                                   ): D17b/DUA/Tr2/D6A/DStA6a_A.v, the r2 port of
           /       D17b/D6A/DStA6a_A.v (replay-free by grep -c) through           's relabel_a1 + repath_a1 and my w9_fix pass
   (stage md5             ). EDITS (                , counted): RETARGET of the image range, 2 x the 11-15 literal range
   (its img_lo and span as numerals) -> `rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo)`, r2 DeflKitF6a's form (as
   the placed DStA6a_2); the other decimals of that value are numeric bounds and stay; the Zify flag Ltac is #[local]
   (                  ). Every other line is the relabelled 11-15 text. *)
(* zlib 1.4 re-walk by mmap-port            (frame 320, DStA6a_1's 1.4 SPLA / HREGSA); was reloc14                                  *)
(*                    (ASan deflate kit, footprint form): deflate_stored on the dsl ASan image, the trip's inline read_buf as one piece (+0x634 -> +0x19c, rbA) against the model's rbpost: DStA6a_8.rb0A, __asan_memcpy from next_in (DeflAwF6a.call_amci6aF), the checksum (DStA6a_9.rb1A and adler32 / crc32 in the footprint form, Section hypotheses per          's        word; the crc tables' shadow footprint a Section hypothesis until                         is answered) and the tails (DStA6a_9.rbt0A / rbt1A). U: DeflStored6u_3.tc_c. Kit: DStA6a_1's (               ). *)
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DStA6a_A () := KReplay.lz_vm "#$+lI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!u`=Z!sD/!tn24list00C<!tlT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DStA6a_1?DSTORED_FRAME6a!t'p<!t',6a!vF25Logic3and00C9!tCT2E17BitsLib2BR!u+g6Segs6a8s6a_segs!{F>Z!zyI1!xirFdC56Stdlib6ZArith6BinInt1Z3mulC!{mr>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!}%82eq00!wBx_!y=$!t$r<ds_hash!t'%!{f;2l!sB=3sub!sC=ad!|d=6of_natC!#9x;lengthC8!uiT7CatExec6wbytes!#5WX:SymEx2Expr2zw!}Vq8dsh_roml!#8_hKBase6a;rom_local6a!ujY6MemRel5cell!vUZ8DSLayout8p!#36%K!xO;3nat!#8:-!sE71!{Xf6ZIface7arr_len!sxrget!vHb6p!#5V$!sldhead!slZZ!sl&;zsl_scalars!t_estrm!t_b9zsl_input!|:g<DeflBlkApi6a:zsl_outA!#Bwh!~=,6RZmisc!s{q3CST!uyt5rod!#33a9!s7$_o!wgi!uf-GDo!tg`6mappedC!#G@7notK!#LiB2!#30l3arr!#=Rr8cs!|#&!t#r:cs_out_!#Bru<cs_avai!}-$!#Iz?!#IUq<region_facts!#@><pow!#A<=!#87b=p_pending_buf!#5oa6zp!}'$!sla5zp_inK!#PL;!wMr;BR_st_fram!#E%34Znat5Nat2Z9is_nonneg!wT<>pow_po!sN'!#H[74True00!sj<:pow!sf&K!#IC:1!#W$;:comparison!t2>7!sL%eK!#Wo@1I4!sg&9micromega:ZM!s1';!s|%!wF$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#[A<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!z1@CZ!sT$Checker_sou!wY?bool!#c<-!sF81!t@A=!t@0C!zI<4find!vgE3!#Nrqapart_ij!tg6;ZifyClasses;rew_iff_rev!#?b2Peano2lt!siB5mkrelI!#M/?0!#6==6inj_lt!y_I5!#R}YFillWinMem5!v8$!ub,5Lists7ListDef3nth!yN=pro!#c%X3D6S@!#FI,_free:zr_!#>#$sK!tAA1!#E1_Acells_write_other!#3sE5!sJF3!#8uA!#3F6!#8u:2!xnD5Psatz06!sOK!tLO!#6-E5!sIE7!{&I!#8:F6!#`>8or!#9@7!uv85!sOK7!#BtaA!#T4,!#Ac%!swa8zsl_SIZE!#L|78eq_ind_r!sD86!sD%!#`V<to_na!#KLs9!#KL$p!#Fa[TreesRodBtrees_rod_clear_wr!#8hf:!t-'6a3R!#SJZ7RomRead<wr_ok_!#c6^!sq':!sq%reflC!#y^?;bv_unsigned!#I\qrom!sL%!#VZa@!s7$_out!v9`!st&>!st,!v<$!th`sub_franges_here!st`:in!ss'!#[%s7zrh_img!#5yE2!#5y75False!#=;[3DS68ds6!#4,$!#>#i3ZRFC>!vHe!#|;&A3FXG4Walk=!z#%!#jf$A!xD`=!#\o$!zy'!#o-UStoreOk<!tb&grows".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac symex_read_hook ::= sh_rd.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import RefDeflStored2 RefDeflStored3 ZChkAdl AdlerModel.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AUB21 Require Import Ck6aStmt.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflAwF6a FlushPendF6a CkStmtF6a DStA6a_4 DStA6a_5 DStA6a_6 DStA6a_8.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_9 DStA6a_B DStA6a_C DStA6a_D.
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
  ltac2:(KReplay.run1z (kr_t_DStA6a_A ()) [] "#'`4p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004=S1=g004[S1>Q1:O1g005;S1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006LS1@g007iS1Af4f3f2O<g009CS1Bg009^S1Cg00:_S1Dg00<3S1E!uR5<QS1F!s4$!s++!s//!s5+!s8%!u|&GO1!s$1S1H!s,%I!s@5JQ!tF4!s~'!sT6K!sT:!s/+H!sZ3!s^%Lg00=6S1M!vP:Q1@O6S1N!vu1g00>GS1Og00>dS1P!sV$O1!tR$!xY$QO2S1Rf4f3O;Q!vv$@CS1S!wiFQ1@Q1Af5f4g00ATS1Tf3!xR$BnS1U!s2&DFS1V!s2&E^S1Wf3O1O?!t8%G6S1XQ!y;$GPS1Yf3O1Q1Y!tr&O3Q1BQ!sG'HjS1Z!sG%Z!sG-XQ1=Q1P!s?%!uT'O3O2O2O2g00JGS1[g00JcS1\!u,&AO2S1]f3O2Q!sB$K@S1^!u<$K]S1_g00L=S1`Q1:f3O2O1O2!s_$O2Q!zyH!v6%g00L]S1af8g00M_S1bf5O1f4O3Q1af7Q!s6,f6O<!|N%!s+%f0Q1CQ1DQ1JQ1KQ1LQ!xC3Q1Rf6f5!ww$Q!wrO8f7Q1Tf6O1Q1U!s,%V!s,%Wf6!w^&!vr'Y!s?%!wT6Q1Z!sB%!wO76!wO7!tvS9f8Q1Tf7!tv%!s,$V!s,%Wf7!tv47!tv>7!tv;7!tv5Q1[Q1]f7!s0&^f8Q1_Q!xw%7!xw\Q1af<Q1bf9O1f8!xm%;!s6-f:!xm5!vIN;f:Q1Tf9!vI%!s,$V!s,%Wf9!vI4:!vI>:!vI;:!vI<:!vI+;!vI,:!vI0g00Nc!uEC5flushp,2ra!uR-p,2HHO<g00P:!sh%O1f4!v<P@f?Q1Tf>!v<%!s,$V!s,%Wf>!#47+QSS1cQ1Df@g00RVS1dp,1pO!#5}$!#4k$S^S1eg00T=S1f!s8$T\S1g!vA$Tf?O1!ua$UnS1h!s:/O7!w&$!t'+W@S1i!t'-2!#9i'jQ1e!s%$f!s6%kQ!t+&U!sp%Q!t#&U!t#9XFS1l!t#'jQ!se,V!se1V!se-g00YLS1m!sj'ZWS1n!sj%!vm&1SQ1W!sX$6!sV%[]S1o!sV$!sH$!sD'4!sD%\fS1p!sA23!sA%^BS1q!x#MAf@!sg'<g00_WS1r!sK$!vx&!u~&!uF&!sQ'5!#3u$!#3{&!}[QBQ1bf?O1f>!}[%A!s6-f@O<f0!w5&BQ!y63!w~'!w:'TfA!w:/!s5&!wy/CQ!xu,!wt/UfB!x[1B!s`6!xV:!s`0V!s`0m!s`&!xL7B!xL&Q!xG%C!x++B!xG&Q1p!s<2!#3?$!x=N!tK$!sb%<Q!x8-B!x8%!s,$!u$$!sL'!x82!us'D!vU<C!vU1C!vU3D!vU<!s`0V!s`0m!s`&!vU7C!vU1D!v?+C!vU-!s<1!vUTEfD!sb'!vU0C!vU%!s,$!u$$!sL'5!{e]FQ1bfCO1fB!{e%E!s6-fD!{e-F!wJ<E!wJ1E!wJ3G!wJ<F!wJ1F!wJ3G!wJ9F!wJ1G!w4+F!wJ-!s<1!wJTHfG!sb'!wJ0F!wJ%!s,$!u$$!sL'5!zw7H!uq<G!uq1G!uq3H!uq9G!uq1H!u[+G!uq-!s<1!uqTIfH!sb'!uq0G!uq%!s,$!u$$!sL'5!z;[JQ1bfGO1fF!z;%I!s6-fH!z;-J!vf<I!vf1I!vf3K!vf9J!vf1K!vP+J!vf-!s<1!vfTLfK!sb'!vf0J!vf%!s,$V!s,%!sL%5!yW0!u5$L!u59K!u51L!tw+K!u5-!s<1!u5TMfL!sb'!u50K!u5%!s,$V!s,%!sL%5!xsYNQ1bfKO1fJ!xs%M!s6-fL!xs%!v&$N!v&9M!v&1O!ul+N!v&-!s<1!v&TPfO!sb'!v&0N!v&%!s,$V!s,%!sL%5!x7-!te$P!tO+O!te-!s<1!teTQfP!sb'!te0O!te%!s,$V!s,%!sL%5!wgWRQ1bfOO1fN!wg%Q!s6-fP!wg%!uZ$R!uD+Q!uZ-S!s<+R!uZWTfS!sb'!uZ0R!uZ%!s,$V!s,%!sL%5!w?+pfT!tJ+S!tJWUfT!sb'!tJ0S!tJ%!s,$V!s,%!sL%5!v|UVQ1bfSO1fR!v|%U!s6-fT!v|%pfV!u?+U!u?WXfWQ1WfV!u?3V!u?%!s,$V!s,%!sL%5!va&!t2NYfXQ1WfW!t23W!t2%!s,$V!s,%!sL%5!vISZQ1bfWO1fV!vI%Y!s6-fX!vI%!u#N[fZQ1WfY!u#%Bg00`iS1sf[O1Q1B!sn%!s3&g00b@S1tg00cGS1u!tyBWfZO1O8f\f[O!#Lw%dYS1vf[Q!#\}'@O2S1wQ1@O3Q19g00e]S1xQ1XQ1;!u4%f0O1g00f6S1yQ!#eH$zO3O1S1{Q!sP'f]f1O1Q!s?%!#VH$i201xpB1120!#43&!wS,!uE$U!s,%V!s,%Wf[!wSW^Q1bf[O1fZ!wS%]!s6-f\!#X'&f0Q1sf]!vp/^!s3$Q1tQ!vfF]!vf$_f^!{Z&vf^Q!vT,Q!v$/`!v$4!u{1!tN'_!tNO^!tN$`f_!tN+_!tN;a!tN>!wI/!tN$U!s,%V!s,%Wf_!wIWbQ1bf_O1!v<%afa!s6-f`!wI,!uo&a!uoOa!uo$cfb!uo+b!uo;d!uo@!t?Kb!t?$dfc!t?+c!t?;e!t?<!w-/c!w-%!s,$V!s,%Wfc!w-WfQ1bfcO1!v'%afe!s6-fd!{Q/!u`Hd!u`$ffe!u`+f!u`;h!u`>!s`$g!s`;i!s`:!v@/g!v@%!s,$V!s,%Wfg!v@WjQ1bfgO1ff!v@%i!s6-fh!v@/vfi!u%;l!u%Fj!u%%!s,$V!s,%WfjO1O5f!sN0k!sN%!s,$V!s,%Wfk!uQ%!#d''!#ZT&l!#Jb$OQ1j!#dU,2S1|!wh&!sU/U!sU'!#d~7!#K]&!sJ&Z!sJ2g00fXS1}g00gfS1~Q1W!sQ$1Q!s2$!sT'1S20!s}0^!#e>&=g00i?S21!s`+O2O1S22g00jZS23!s>+S24O2!s`/Q!s[$!t1+O2S25O1S26Q!s\$!tJ-7O2S28!tO&[g00l7S29Q!sw%[Q26Q2!#RJ'!#E#VoQ1bflO1fk!yD%n!s6-fm!#=^$!wh1n!vm%!wV9o!wVFo!wV9Q1}!w@%!sG$1Q!w=<!v[%!sL%!w8%:!vU%!s9%S2;O2Q!vR,Q29Q!s9$!vM&:!vM1!u94p!u9Fp!u9Cp!u9Hp!u9,<!u9&!s9$S2=!u95=!u9,<!x^]sQ1bfpO1fo!x^%r!s6-fq!x^5Ufr!v-Fs!v-Cs!v-Hs!v-,>!v-&!{m&?!v-5?!v-,>!x?>Vft!tkCt!tkHt!tk,@!tk&!s9$S2A!tk5A!tk,@!wq[wQ1bftO1fs!wq%v!s6-fu!wq5Vfv!u`Cw!u`Hw!u`,B!u`&!s9$S2C!u`5C!u`,B!wK3!tE'x!tEHx!tE,D!tE&!s9$S2E!tE5E!tE,D!v}Y{Q1bfxO1fw!v}%z!s6-fy!v}+!u:'z!u:H{!u:,F!u:&!s9$S2G!u:5G!u:,F!z|4!t%4|!t%,H!t%&!s9$S2I!t%5I!t%,H!v;Vp+01@Q1bf|O1f{!v>%~!s6-f}!z=/!ty4~!ty'!tv&!s6&!ts33Q1W!t8$!sE&!u#%!#;j1!sF,!s&$2!sf6A!sfBA!sf,!u~VDQ1b!sl&!t[%3!s?&C!s?4p+01B!v8%!tp1C!tpBD!tp,g00lU!trC!#}D?!v@$!vC$1@!sD$!tG$!s0$g00n0S2JQ1jQ1E!$6?0!$69'2KO1S2L!s2%MO1S2NO2S2OO2S2PO2S2Q!t0,29p,1S!uP%1^p,1S!$5r3!$7`4F!#|c,2RO1S2S!uv$!s$32Q2OO2O2S2T!t@%g00nMS2UQ29!#xO'O2S2V!tM%!#xc,|O2S2W!sf$S2XO2S2Y!u'/!#pN'O2S2Z!sd'i!sd0[!sd&\O2S2]!sd1l!sd,^!sd'!#j3'!#F:$!#7''2S2_O2S2`!sv&aO2S2b!sv/g00niS2c!s{'!sx&!s7'Q1RO2S2d!v++e!t[1n!t[,f!t['!s:&!wS32K!v},S2g!w$&S2hO2S2i!tb1106S2j!z4$!t'%k!tf'!s;'Q28O2S2l!sk&mO2S2n!sh/1<S2o!sh-pQ2U!sh$!s;'!#:Y%20O2S2q!t]+rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!~m%2QQ2z!~8VI!}w&F!}w%E!~8+H!s?4p+01G!~8$!t;&BQ2TQ2y!tDVM!t'&J!t'%I!tD+L!s?4p+01K!tD%!t;%BQ2YQ2x!tDVQ!t'&N!t'%M!tD+P!s?4p+01O!tD%!t;%BQ2]Q2w!tDVU!t'&R!t'%Q!tD+T!s?4p+01S!tD%!t;%BQ2bQ2v!tDVY!t'&V!t'%U!tD+X!s?4p+01W!tD%!t;%BQ2eQ2u!tDV]!t'&Z!t'%Y!tD+\!s?4p+01[!tD%!t;%BQ2iQ2t!tDVa!t'&^!t'%]!tD+`!s?4p+01_!tD%!t;%BQ2nQ2s!tDVe!t'&b!t'%a!tD+d!s?4p+01c!tD%nQ2sg012AS2{!$AW3!$G;<!$H:42!#9C,5O1S2|!#944S2}O6!uH1Q1R!tu&g!tu&e!tu%dO3S2~p+01f!$BpN2}!tk92RO1S30O1S3!t_/32!tL&h!tL533Q2~Q1T!tR%1Q1U!s0+V!s0+W!s0&O?S3!#r0$!#B^$Y!sH+!$>V8!sE+!$>Y5!sB+!$>\0S35O2g012\!#?qS2}Q32p,2HH!w0$!t/$!ud$!ub$p+01`g0146S36!#A=2f!vH$2S37O1S38!#;#&_Q37!s>%9Q!s[&:!v^%2S3:O1S3;!sQ-!s7$<O2S3=Q36Q25O1S3>!sG&26O2S3?g014[S3@Q1jQ2NO2S3AQ!#?=%jO2S3!#E9'NO2!s?&2OO2!#^H$S3C!s/'D!tF'!s\$Eg015CS3Fg015_S3G!t,%f1O3pB0000i212HapB0121S3HQ3EQ3F!t9'!t-+pB1!sF$If1g016CS3Jg016]g017C!t<'O2Q3BeS3KO1S3LQ3C!x=$=g017dS3Mg018DS3NO1Q1>Q3NO1g0190S3O!sK%9NS3PQ1=f!xZ$Q!t8$9lS3RQ1=O1O4S3Sg01:JS3T!s8$g01:hS3Ug01;LS3V!s;'<7S3Wg01<VS3XQ3Xg01=6S3Yg01=VS3ZQ!sQ&Q3WQ!sG$Q!sB$>:S3[!tX%>eS3\!s1%?HS3]!u>$3O2S3^g01?kS3_Q1=Q3!tw$`O3S3ag01@NS3bQ!sT&!#D{%2S3cO4g01A5S3dO7Q1yQ3XO1Q!tU9Q!tP$Q!tK$Q3^Q!t6%2}O2S3eO3S3fQ3bQ3cO4Q3dO7S3gO8g01AU!ss,YO2S3hg01B7f0f2Q!wo$BiS3ig01CIS3jO2Q1XQ!s6%if0f!w~$jO3dg01DU!t?$9f1O3O4S3ki224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yf$5i264__x2!s4$6!x|%Q1[Q1\f0!v\$f!#E0&\f1!u]$f2!z005!s+$6f0p+01l!~&$p!#7i$i277__arith!tH$7i286__sat5!s6$8i29!s6%4!s6$9!s<':5cstr1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$<!tg%!#3G&O2S3l!~@&eQ38Q39Q3;Q3=Q3>Q3?Q3AQ3DQ3HQ3IQ!{c-!x7$MQ!{\/Q!{W$Q3Qf1Q!{W%!yq$mO4Q!{@&Q3U!y49!yK>g01E4S3n!yP'cO3S3oQ!zP,F!zP+p!yU+q!zN,qO8Q3hQ3k!xX%!xL%!xC%!x;%!x3%i2=4__x3!s4$=!uZ,!$Nn$0f!t/$r!yj$!s9%1f2O2!uX%s!xH5!s+$=f0!#<E%_!#6G+kO2O1S3t!xh%+01`O!x8%7!x8%!xD/!x;%!x2%!x&%OCQ2{Q34Q35Q2{!$84$Q2~!$H1D!#8A&!$H4+!s8+!$?Z,!sq$!$@=8!sg4!s8,O7S3u!sj1!$9l8!sj4V!sj0v!sj$m!sj'!$4c5!sU'6S3w!sS$o!sS%!sJ$!sF-4S3x!sF$p!sC63S3y!sC$q!#?_I32Q!#>r%!sj+<S3z!#q-,!s=&!#?1A5S3{O2S3|O2S3!}/$~O2S40O2S41O2g01EWS42!#>D]Q1fQ1kg01FnS43g01GYS44!s<%O2Q3Bg01H1S45g01HVS46Q1=Q44Q1_Q2Ug01I5S47Q1fQ29Q3JQ1=Q29O2S48!x4$j!s:&1jO2S49O<!#35G!#3+3!#;>$!~r,!#9$?_!tS,:g01IWS4;!s<&!tU%<!~S&!~C;Q3Bf0!|oN4Q43!v1$k!$V`&!s%2kO1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4C!#@X$!#[?+4O1S4DO1S4EO2S4FQ45Q!wC1Q47!w&&49Q4CQ4E!w3&!sX%G!w3~!w3+4<Q!v{+!tE%H!v{C4F!v{QO@g01J>S4Ig01KES4Jg01Ka!x=$=O2S4KQ1fg01LAQ2}!{c%2sp!{h1O6S4Lg01MTS4M!s`%Q29Q29O4S4NO4S4OQ4JQ4KQ1kQ4LQ4NO4!|l$N4S4PQ1Dp!#J6$!#61Fg!#613!s8$p!#H7/UQ!#H,4g!#H,%4QO1S4R!#GZ+!s7%SO2S4T!#H0/fO2S4UO1S4V!sT-U!sl%W!|m~!uw'O2S4XQ3bQ4X!xeC1[!vT,!sc'!xwCS4Y!xz/S4ZQ4RQ4TQ4VQ!uV=p-0Q!#?Q6PQ1=f!u%$[!#?DAg01OCS4\!#?`SQ4:!{v$^!v+&g01OgS4]!sX7f3O6S4^!#G/J4:Q3b!t$,S4_!#@4Bi2>4__p!#EW$>!v4&1B!#MG$f0!#EI+29!v5%`!#?{3>f0Q2X!{^+fMO3!wxA!wu/!wrC@!#5D&7O1S4aO2S4bQ!#OB'4a!#OB+JQ1j!s7$S4c!#OM'4d!s/'e!#Nh%!#O8$4a!#O8+!#O2%4f!#O2/!sk,!#O2%4gQ3LQ4df4Q3KO1S4h!y],1!#Nv%PKS4iQ3Ng01PkS4jg01QWS4k!sD%R@S4l!sR$kO2S4mQ!s?$Q!s:&!$hB%2S4n!s9'!}q$oO3S4pO3S4qg01RiS4rO2!zw'O3S4s!#GO2!s+%mf2!}k'O4f!}w+O4S4t!#G_B!{<:!zb:5O6S4u!~pB!#H7%g01SUS4v!uo$<!#H:&4O2S4wO3S4xO3Q3bg01T8S4y!sL&11Q2M!uc%z!{A&O7S4{!{{,!#IvTQ3cg01T[S4|Q4x!#4G&!#P}H!#JS&!u=&XQ3cO3O3S4}Q3bQ!u,,8O3S4~!}C'50O8!#JSH!#JK$!}I1!s%%Bf3!#JY&!#nc$f!#yj$!#mm%51!#[[$f!$6=%f3O2S52O!s['!s=%!#6X$f!$sI$!{N0!#K47!~C,V!#]4+!#:l-21!#:l$!~_'PfqO6!~a%i2?!#Pd$!~k%?!~q5i2@!sH%!sX%@!sN-!#3/OL!}D0!{{;!#PX&!|%/!|5:!|2Z!yPAe!#Po,5O2S53!z8'!|j:4O6S54!zX/!{QW\Q1=Q53Q3`!|m$!#8p+!s}+4_!z[P>S55!zX-!#76$}f1!#W8$!#WI%2!#[8$56!#9:,2!z+B>S57f0Q2P!#Wc'mfUp+01bO!#WO$!#9LGS58!yFB4bQ4eQ4fQ!#7}&Q!#7v3!y[6Qf!#6c33!yT-!s2-!yV\!#6GC!yS$4DO2S59Q3bQ!#5i,!y;aoQ3bQ59!#5aP!s[$!#5:'!#57VS5:!#5:6f!#5'&Q3s!#4l&!#4}$;!#4bKS5!$'N&}!ye$O2S5=!#Y14oO2O1p+020fXp+01d!#4l&!s+$?!z/:!#4X;S5>!z;B1=!s%34iQ3NQ4j!#>Q/4?O2S5?!s:1>O2S5@!s:'mQ4nO3S5AO3S5BO3S5CQ4rO2!sw3!sl3=O2S5DQ4oO3S5EO3Q!#?;15FO3!#6@8PQ1=f4O2S5Gf2!s5&5O2S5H!#6=$!sL%!{m%f3!s\06O2S5If6!|4/S5JO4S5K!#H;DUBS5L!{=V!#=C$!#gH$!|J$2SO2S5MQ3eO3S5N!s-$!#G]05O!#>?P!#@V'GO2S5PO3S5QO3S5R!|`$N!#@A+5S!#@AaQ4|Q5Q!}Y4U!v6\pQ4wO3S5T!ty$M!ux+U!#9gfM!#9g+!#dr'5V!t$+!x=W!#BA$!su+!sSA!uL%!xF-W!#4Q$S5X!#4XPi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%!#i<,!s%'g01UfS5Y!#4s$Q1\f5!#j=$5Z!#l1$0!#fz'!#CZ&4O2O2Q5Z!#CZ$[!#CZ1!||$\!#CZ'4!s7%]f7O2S5!$49$\f8!#<j%_!sD%`Q!tO'f4!#D2-5O2O2f6!tP+6!sl%a!~@%b!#6e3!#6qBA!s+$B!s+$C!#hu'!#Dc'!#hm%!#XY/m!#Dk06fmp+01`p+01aO:!#7/,!#[E<@i2D1A!s3$DQ2{Q3uQ41Q!#cxc4=!#`B&fQ4=!#Px'!#_b%!$:Z$5cO2S5d!#__9fQ29Q48Q4=Q5c!#__%!sX%e!#__~!#__':!#__+!tE%f!|F+!#Yx95d!#c\W4=Q!#b|&5c!#`s$5g!v39!v&%5e!#bl%!#ba~!#ba+5fQ4;Q!#bVD5g!#bVRQ4IQ!#aO'4=!#aO+Q!#aJ-!#ob<g!#ob3!#a@5Q!#LlF!#e{c3bQ!#imD1[!u;$j!#`#D!vH/S5h!#_|]!#_rC!#Gs;_Q!#^{/!#^ND!#Ej&i!#^I+!#L#$!#^I&!#^?6S5jf0Q2\!xV+fI!#^Bm!#KqG!#Dn1!#\J%g01V@S5!s1'i!sT$jO2S5lQ4nO3Q4oO3!#D+5m!wA,!#[rD{!#@be4w!#K=P!#B_4!#Yx$5n!#KV/S5o!#Yjc!#YJ+f3!#Y?,5!#Y3NS5pf0Q2Z!#Y64U!#Y6,!yS'Lfm!#KH`Q58Q!#KKd!#JR'!yV$Q5lQ5@O3Q5A!yI,5FO3S5q!yD+!#I>CQ!#G$hP!xN+r!suC!#FHD!#Eha!z1%!#Eh+!#E;+s!z:VA!#E'$!#D{:Q!#D<+f5O3Q5^Q!#Cb05\!#CV%!#CCbS5t!#CFCU!#CF,!z{'6fi!#CFT!s-$!#CA$vQ40!#CAe>!#CA,>!#CA+QO2S5u!#C4B>Q1Q!$#z&!sX$v!#C4~!#C46!tE%w!#@=Cu!#C4X>!#C4'1Q!#C4%x!#C49!v&$5v!#C4~!#C44w!#C4Ix!#C4`>!#C49!$3+<g!$3+3!#C45MQ!#@|HQ5iQ!#>x$a!tB+fE!#>x~!#>x5!#>&,!#[-/!#Z`%2Q3m!#j6g!#c^B!#X{$!#cSM!#8I,!#=|XQ!#='$^!$M&+!xY/!#='&!w^'Hfi!#='~!#=';!#<L,!#o045Hf4!#o0;5J!wsE!#;79!#^?T53O3!#[1$!#^-,!#>%f3!#DG2!#<Ee!#:y,Z!#:y9V!#:y,!xq'6fe!#:y_wQ3~!#:ye@!#:y,@!#W</GO1S5yO2S5z!#;%B@Q5y!#W7&!sX${!#W7~!#W77!tE$|!#82Cz!#;%X@!#W7+y!#;%%}!#;%9!v&$5{!#;%~!#;%4|!#;%I}!#;%`@!$9`/WR!#;'+!$FE9g!$]#$!#:l+I!$Fy$!s\DO6e!#;;P!st,f=!#;;O2fe!#;?_!#V]l^!#5}I!$D]%gO2O3S5~!#;0;!yH@~!#vi1!#WoF!#Wl'f1!#h2'2gO2S60!#v]&!$PE%!s=$!$4d2!$7G,f!wt,@!wt0!#;OT1!$tN/g01XcS61O2S6!tO%eQ5!$a-%!zH$!s7$>!s\%!s7$Q3<O2S63!sS&!#<@L!#R?'5B!#u|8@Q!#uc5O3S64!#A[B!#<}$G!#<}-S65O4S66f1Q!$VkF!#u3h30O2S67!#u3$68!#u34!y{G68!#=Yi!tm%cQ3pO3S69!t&$7!#=g2!#sg\67!#sg+c!#>f3!#TzV~!sr1!sS@!uF%!vw+!#UL$!#@$TQ!#Ct/!#s,,3!#s,$6:!s-&;!#s0&60Q6:!}r'5;f4!$0@'5!$`t$3O2!#Uj+3!~8$!sK'5]!$7^$!#UkL!#Aa&!#AW'!~e'6!#AC,7!~o-!#7_<!tb%6!#ME$!uB&3!%$K,O2eO>!sR$!#Ag$xQ3}!#AgeB!#Ag,B!#Ag/5O1S6<O2S6=!#AgBBQ6<!#Ag%!sX%>!#Ag~!#Ag6!tE%?!#>pB6=!#AgXB!#Ag'6<!#Ag$6@!#Ag9!v&$6>!#Ag~!#Ag36?!#AgH6@!#Ag`B!#Ag/YkQ1}Q20Q1}!$a|%!$we$i!$we%!#Ad&O3!%-O-!$Tg6f0O2S6A!#V:$!s3%BO7i2E1!$rk$Eg01ZI!%>j'!#B3&1S6C!tK+!tH%!t7=6AQ6BO7!sv%p+01EQ20f[O6!se,h!se>2q!#X$%2!tm$DO7!#Xd+i!s^A6!sK$!$x7$f0!$Vv5h!$Vv%6EO1S6!$M;&1_Q6E!s>%G!$Vs/gO2S6HO1S6I!sQ-H!sQ%JQ!$Ta0Q6FQ6GQ6IQ6J!#EMDr!u@,f9!#ENO!t5A!#YcC!{e4S!#EMY54!#;cAo!|9$!#E7550!$C&N!$C#-f!~x$3r!#Dd2!$+z,2!$J-4!#9G0>f0Q2pQ2q!wH-<!$m|/!#DzT!xiH5Q!$DC2nfVp+01c!$DCN!xnYQ5:Q5<f0Q!$>x520!$>x&1fYp+01e!#\Qa!tpA!#\H1!#FS9!$=-$!#\6,!$=%85Hf5!#Fj-K!$F2F!#\]Zo!#\G:5X!#[QZ!v+3!#BX-4!#BP%L!$6_'S6MQ1[Q3rQ6L!{f-3f4O2S6Nf5!#Ba'6!#Ba$4!#Ba0!|5-4O2O2S6O!sZ+^f5f6O2S6P!#ByR!#qf$!$wt6lO2O1S6Qp+01m!}$17p+0!#:c$bO8!z+-!#]Z=i2F2Zi!s4$FQ6C!#9H$o!#;T+!%4;&f!#;T$eO3S6!%~{'!#7u$1O4e!sg$!#C`$yQ3|!#C`eA!#C`,A!#C`-2KO1S6SO2S6T!#C`BAQ6S!#C`&!sX$U!#C`~!#C`7!tE$V!#@iCT!#C`XA!#C`+S!#C`%W!#C`9!v&$6U!#C`~!#C`4V!#C`IW!#C``A!#rL8!%KQ+!#@f24S!v>$J!$/d$Ze!%}W$1[E!#@b-Q29O4i2G1ipB012Gp!#^{/AQ!$meH!#@,+m!t_,!#@,Q!#rjd!s%%!#Xc2DQ4q!#Xc3!#nS=!#9='!#8n,!s20!#9U7!s+$6K!s[3!#9r/5Q3mO4!$Xk^!$^c87O6!#`WJ!s/%!$Nl$6O2!$Oy&|O2O3S6XO3S6YQ!$YLm!$qH%!t4%LO2S6Z!t#&S6[!#Z;h6ZO3Q4|Q6!$v]&S6\!#D`/!#p~a>!yz61Bf5!#;C%0Q6N!$hP'!#Ic$!&ek$X!y$$NQ6P!$65$6O!$6-6!$-MH>f0Q2kQ27Q!%uv'!#x1%1Q!%_13!s>%!%bZ$!}B+<f]faO9!}F-!#xP~!#xP-!}L8!$Y~%@O2S6]Q5C!}W'!sM26]!#cX8!}uD!$Yh$7O2f8!}G-4!}|H!sh/8!sh2!s2/!#Dy,8Q5I!~8I!#DqY!}L%!#z:M!|lE!|4/X!|4dCi2H4__x!#Tl$Hi2I4__x8!s4$!y+=5YQ!#Ep$!|W$5aO2!#Ew,29!$TH$!%k$%f3!&iK$^f8f9O!$r3%6P!&i`&5_!$8F$!#F3&5!#F3-6O2O2!&j2,7!xG$5!#F,;!$8yO!s+$H!s+$If0!}[21mO1O1!#ba1!%is3m!}h66fYf]p!#c&+=!}r-!#Fk=Q1pQ!#F<43!#F<-zQ3{Q2{Q1sQ2~O!&:j+!s4$S6^Q1!&5<A!%<k$!%<0+8!%<w$O3S6_!sc$vQ2~Q3lQ2}O3S6`!&0%1!#\s9f1O4!&0>5S6aO2S6bO2S6cO2g01\_g01^!s[$gQ2~fxg01_!#Z`+g!#@M'dg01`O!t2&!tS$BQ1[!t;$g01aXS6dQ18!#M7$e!#E9%eQ63!yD$nf1!#TMG!#5<=5D!$KW,!$K1,!#qn44p!#qn7f!#5?1!#qD$!#4T-m!#qi0g!s5/O!$wkw!$q,$!#m{I3cQ4;!#=B%59Q67O3S6h!#?Bh6hQ!$wr7!#?4WaQ!$r\7!v?;g!umM3fQ3eO!$1~&O7S6i!#pxe!{0$f!$TB$2Uf1Q5;!#TG$jQ1[Q6Nf1O2S6kQ1[Q56!#U=$l!$T|%6:f4!s\%4Q6!s\&m!#p_N!#TY/m!#[J%1nQ!|\%8!&v4%!#TX$!~@$c!#po/!#LhB2i2J2Hx!uk$J!s+$0!#O+G!#^f5lfTp+01a!$|'O6n!t=B!#^iU1n!vE'ofW!v1%!$vc`6oO8O5Q2{Q6^Q6cg01b!#7l&4iQ4KQ!%Bb&p!%hz$!tY-d!#YS$pO4Q3MQ4KO1S6qO3S6rp!#6P%p+01Xftg01c\Q!s=&p!#6X3dj!sB'O2Q6nQ6og0!#vU%eQ6pQ6q!s1+!%WfI!$-X>!|}@^!#~b1!|g?!v5$[f0f0O2!{J%!%[6%O1!wX-!#QdB!%Z0L!#jV>!#alD3o!uKH!#34$!~z'[Q3rQ3r!uV'!}z%f0!#?g&O2!u_MO7O9!#V?$gDS6s!ys6fQ3<O4Q6qO3f0O2g01hLQ2}!#^T-!%JJ3p,2HL!#<NB!#N62!#;T3!s+0!#Sj%4Q6g!#IT@!sO,5!#J10!#I3[!%4yW!$-m$1O2S6t!#<?Y6t!%_S+30O1!#Ts$u!#9`'g01ie!sr7O5!#<ibu!#<ir6t!sr3!w3:6i!#XU:6O6!$-CZ!s+$!#U?35YQ6jg01jIS6vO2Q6kQ6l!s<$mf7!#TxS>f0Q5!&0Q$[p,1Sf7!#<s$7!&2T%g01jfS6wO!#t7$!sQ'!$xi+!sV+2W!sH2i!sH4[!sH2l!sH4`!sH1!&08&!sH-d!sj2n!sH36!tx2!#L&+!sk,l!sI$6vO2!s$/Q!#lI%f7!#>i$6p!#lCQQ!#493!#K5%4!#4P2,1SQ6w!s>4!&5?/!sC5i!sC?!$Xn&2_!sC5!&3x-!s`5!&3Z&61!s`6!&2r-!#6N$!s$1f1O2eQ6sg01kj!%Y~>!sO$O:!#Aw-O8Q2{Q6_Q6bQ19Q1xQ6s!#OGIgO1O8Q6eO2O1g01m!wr$fp+01ip+01j!#O++f1frf1f0O2O6!#CD/6_e!tM$`Q6ag01nZ!sW$!wx%!%~G1flO6!#P=$g01oe!t:,!t50m!t5&5!uZ04!#Yy&zefj!s4'!s:'4!sr$[!s3$!&'tN33!#AG%fO<ei2K3HIN!t>$Ki2L4HOUT!s4$L!t`%n20010!s#$12!s/&i2M1H!sK$Mi2N5Hstrm!s5$N!sZ+1!sZ3!sU'O3HP!#YW$O!sSEP3HHD!s3$P!sSEQ3HPV!s3$Q!sSER2HW!s2$R!sRES2HS!s2$S!sRET3Hsp!s3$T!sS?2!sS$U3Hol!sS$Ui2V3Hao!s3$V!w@=!t5'W4Eout!s4$W!sTEX3Ein!s3$X!u8EY2Lh!s2$Y!sREZ2L!uc%Z!sRE[2Lw!s2$[!v7E\2HC!sR$\i2]3HGR!s3$]i2^2MF!s2$^!t?E_3HAG!s3$_!sSE`3HR!z$%`!sSEa3HR!tn%a!sSC!wcEb2Z!xe%b!sRC!s+$F!sxEc2Zs!s2$c!sREd2C!x\%d!umEe2C!x\%e!sREf2C!x\%f!x\Eg3HRL!s3$gi2h3Ha!%b[$hi2i3Ha!sy%ii2j3HS!%{}$ji2k2H!y'%k!uZEl2H!#3x$l!sR'1!sR<m2b!vZ%!#5#$Ei2n1X!s1$ni2o1!s<%oi2p2m!tt%po").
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
Local Abbreviation call_amci := (DeflAwF6a.call_amci6aF ROM mem S p zp ds flush ra sp K FR RNG HA HF AMEMCPY).
Local Abbreviation emit_finish := (DeflAwF6a.emit_finish ROM mem S p zp ds flush ra sp K FR HA).
Local Abbreviation rb0A := (DStA6a_8.rb0A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation rb1A := (DStA6a_9.rb1A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation rbt0A := (DStA6a_D.rbt0A ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation rbt1aA := (DStA6a_B.rbt1aA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation rbt1bA := (DStA6a_C.rbt1bA ROM mem S p zp ds flush ra sp RNG HA HF).
Local Abbreviation rb_tower := (DStA6a_9.rb_tower p zp).
Local Abbreviation top_agreeA := (DStA6a_6.top_agreeA ROM mem S p zp ds flush ra sp HA).
Local Abbreviation SPLA_top := (DStA6a_4.SPLA_top S ds flush sp).
Local Abbreviation FRMSA_top := (DStA6a_4.FRMSA_top sp).

(** * The model's read_buf (U: ReadBuf6u.rb_io / rbx_cs, DeflStored6u_3.rbpost_eq) *)
Definition rb_ioA (st : cstrm) (len : Z) : cstrm :=
  cset_total_in (cset_next_in st (cs_next_in st + len)) (wrap64 (cs_total_in st + len)).

Definition rbx_csA (st : cstrm) (wrap n : Z) : cstrm :=
  let bytes := arr_slice (cs_input st) (cs_next_in st) n in
  let st1 := cset_avail_in st (cs_avail_in st - n) in
  rb_ioA (if wrap =? 1 then cset_adler st1 (adler32_upd (cs_adler st1) bytes)
          else if wrap =? 2 then cset_adler st1 (crc32_upd (cs_adler st1) bytes) else st1) n.

Lemma ss_ssA : forall X a b, set_strm (set_strm X a) b = set_strm X b.
Proof. intros [] a b. reflexivity. Qed.

Lemma rbpost_eqA : forall s n, 0 <= ds_wrap s <= 2 -> 0 < n <= cs_avail_in (ds_strm s) ->
  let X5 := set_strm s (rbx_csA (ds_strm s) (ds_wrap s) n) in
  rbpost s n = set_strm X5 (cset_total_out (cset_avail_out (cs_emit (ds_strm X5) (arr_slice (cs_input (ds_strm s)) (cs_next_in (ds_strm s)) n))
                                             (cs_avail_out (ds_strm X5) - n))
                                           (wrap64 (cs_total_out (ds_strm X5) + n))).
Proof.
  intros s n Hw Hn X5. subst X5. unfold rbpost, read_buf, rbx_csA, rb_ioA. cbv zeta.
  replace (if n <? cs_avail_in (ds_strm s) then n else cs_avail_in (ds_strm s)) with n
    by (destruct (Z.ltb_spec n (cs_avail_in (ds_strm s))); lia).
  replace (n =? 0) with false by (symmetry; apply Z.eqb_neq; lia).
  destruct (Z.eqb_spec (ds_wrap s) 1) as [W1|W1].
  - rewrite !ss_ssA. first [reflexivity | f_equal; destruct (ds_strm s); reflexivity].
  - destruct (Z.eqb_spec (ds_wrap s) 2) as [W2|W2];
      rewrite !ss_ssA; first [reflexivity | f_equal; destruct (ds_strm s); reflexivity].
Qed.

(** * AF and the frame across stores into the z_stream *)
Lemma AF_strm_agree : forall m m', AF m -> agree_out [(strm, 112)] m m' -> AF m'.
Proof.
  intros m m' HAF Hag. pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & _ & _ & _ & _ & _ & AS6 & _).
  unfold amem_rng, SHB, HIGHMEM_LO, zsl_SIZE in AS6.
  apply (AF_agree_gen _ _ _ _ _ _ _ _ _ _ _ HA _ m _ HAF Hag).
  - intros x [Hx|[]]; unfold SHB, HIGHMEM_LO; lia.
  - intros x Hx Hi. apply (zrh_img _ _ _ _ _ _ _ HL x); [| exact Hi]. unfold ZRF. cbn [in_franges].
    destruct Hx as [Hx|[]]. do 6 right; left. unfold zsl_SIZE; lia.
Qed.

Lemma top_strm : forall m m', agree_out [(strm, 112)] m m' ->
  forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs m' a w v.
Proof.
  intros m m' Hag. apply (top_agreeA _ _ _ Hag). apartF 0%nat 6%nat A06.
  intros x [Hx|[]]. cbn in Hx. lia.
Qed.

Local Ltac strm_agree :=
  repeat (apply agree_out_wbytes;
          [ | rewrite ?length_Z_to_le_bytes; cbn; lia | rewrite ?length_Z_to_le_bytes; cbn; lia
            | rewrite ?length_Z_to_le_bytes; cbn; apply sub_franges_here; lia ]);
  apply agree_out_refl.

(** * The tail's five z_stream stores at the DI level: next_in / total_in (rb_ioA), then the emit (emit_finish) *)
Lemma rbtower_DI : forall m1 M Y len,
  DI m1 M Y ->
  cells s6a_segs M (OUTB + Z.of_nat (length (cs_out_rev (ds_strm Y)))) 1 1 len
    (fun i => bnth (fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm Y)) (Z.to_nat len)) (Z.to_nat i)) ->
  0 < len -> len <= cs_avail_out (ds_strm Y) -> 0 <= cs_next_in (ds_strm Y) ->
  cs_next_in (ds_strm Y) + len <= arr_len (cs_input (ds_strm ds)) ->
  0 <= cs_total_in (ds_strm Y) < 2 ^ 64 -> 0 <= cs_total_out (ds_strm Y) < 2 ^ 64 ->
  let Y' := set_strm Y (rb_ioA (ds_strm Y) len) in
  DI m1 (rb_tower M Y len)
     (set_strm Y' (cset_total_out (cset_avail_out (cs_emit (ds_strm Y') (arr_slice (cs_input (ds_strm ds)) (cs_next_in (ds_strm Y)) len))
                                                  (cs_avail_out (ds_strm Y') - len))
                                  (wrap64 (cs_total_out (ds_strm Y') + len)))).
Proof.
  intros m1 M Y len HDI Hcl Hl Hla Hni Hnl Hti Hto Y'.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof HDI as (_ & (_ & _ & _ & Zs & _ & _ & _ & HC) & _). pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  apartF 6%nat 7%nat A67. unfold zsl_SIZE in Hstrm.
  unfold DStA6a_9.rb_tower. cbv zeta.
  pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m1 M Y (cset_next_in (ds_strm Y) (cs_next_in (ds_strm Y) + len)) 0 8%nat
                (INP + (cs_next_in (ds_strm Y) + len)) HDI
                (zsl_upd_next_in s6a_segs M strm zp S (ds_strm Y) (cs_next_in (ds_strm Y) + len) Zs ltac:(lia)
                   ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI1.
  pose proof HDI1 as (_ & (_ & _ & _ & Zs1 & _) & _).
  rewrite (Z_to_le_bytes_eqm 8 (cs_total_in (ds_strm Y) + len) (wrap64 (cs_total_in (ds_strm Y) + len)))
    by (rewrite wrap64_mod; change (2 ^ (8 * Z.of_nat 8)) with (2 ^ 64); rewrite Z.mod_mod by lia; reflexivity).
  pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m1 _ _ (rb_ioA (ds_strm Y) len) 16 8%nat
                (wrap64 (cs_total_in (ds_strm Y) + len)) HDI1
                (zsl_upd_total_in s6a_segs _ strm zp S _ (wrap64 (cs_total_in (ds_strm Y) + len)) Zs1 ltac:(lia)
                   ltac:(unfold zsl_SIZE; lia))
                ltac:(reflexivity) ltac:(reflexivity) ltac:(cbn; lia) ltac:(cbn; lia) ltac:(lia) ltac:(lia)) as HDI2.
  assert (Hcl2 : cells s6a_segs (wbytes (wbytes M (zw (strm + 0)) (Z_to_le_bytes 8 (INP + (cs_next_in (ds_strm Y) + len))))
                                  (zw (strm + 16)) (Z_to_le_bytes 8 (wrap64 (cs_total_in (ds_strm Y) + len))))
                   (OUTB + Z.of_nat (length (cs_out_rev (ds_strm Y)))) 1 1 len
                   (fun i => bnth (fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm Y)) (Z.to_nat len)) (Z.to_nat i))).
  { do 2 (apply cells_write_other; rewrite ?length_Z_to_le_bytes; [| cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]).
    exact Hcl. }
  pose proof (emit_finish m1 _ _ (cs_input (ds_strm ds)) (cs_next_in (ds_strm Y)) (Z.to_nat len)
                (cs_total_out (ds_strm Y) + len) HDI2) as HE.
  cbv zeta in HE. rewrite !Z2Nat.id in HE by lia.
  specialize (HE Hcl2 ltac:(lia) ltac:(cbn; lia) Hni ltac:(cbn; lia) ltac:(cbn; reflexivity)).
  eapply DI_eqst; [exact HE|]. subst Y'. rewrite !ss_ssA. reflexivity.
Qed.

(** * adler32 / crc32 over the copied bytes at next_out, from sp - 320, at the DI level *)
Lemma ck_facts : forall m1 m X n,
  DI m1 m X -> AF m -> 0 < n -> Z.of_nat (length (cs_out_rev (ds_strm X))) + n <= OLEN0 + AV0 ->
  forall FRc : Z, 0 < FRc <= 160 ->
  1 <= OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))
  /\ HIGHMEM_LO + FRc <= SP /\ SP <= 2 ^ 47 /\ mapped m (SP - FRc) FRc
  /\ amem_rng (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) n
  /\ (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))) + n <= SP - FRc \/ SP <= OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))
  /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.Mem.mem_inv s6a_segs m /\ shbase_ok s6a_segs m /\ stk_shz0 s6a_segs m SP FRc
  /\ shz s6a_segs m (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) n /\ ck_tabs_shz0 m
  /\ rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo) /\ rng RNG (SP - FRc) FRc
  /\ rng RNG (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) n
  /\ win_shad_rng RNG (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) n.
Proof.
  intros m1 m X n HDI HAF Hn Hon FRc HFc.
  pose proof HDI as (_ & HR & _). pose proof HR as (_ & _ & _ & _ & _ & _ & HM & HC).
  pose proof HM as (_ & HRD & _ & MF & _). pose proof HC as (_ & _ & _ & _ & _ & Hao & Hol).
  pose proof (proj2 (dsh_roml _ _ _ _ _ _ _ _ _ _ _ HH) m HRD) as HMI.
  pose proof HAF as (RTC & _ & _ & _ & _ & _ & _ & H7 & H8 & TB & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & _ & _ & _ & _ & _ & _ & HOUT & _).
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & _ & _ & _ & _ & _ & _ & A7).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI. pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (FI & FK & _ & _ & _ & _ & _ & _ & FO & _ & _ & _ & _ & _ & _ & FOw & _).
  apartF 0%nat 7%nat A07. pose proof (zrh_O _ _ _ _ _ _ _ HL) as UO.
  unfold amem_rng, SHB, HIGHMEM_LO, DSTORED_FRAME6a, DSTORED_FR6a in *. unfold mapped in MF.
  split; [lia|]. split; [lia|]. split; [lia|].
  split; [intros x Hx; apply MF; lia|].
  split; [lia|]. split; [lia|]. split; [exact HMI|]. split; [exact (proj1 RTC)|].
  split; [unfold stk_shz0 in *; eapply shz0_sub; [exact H8 | lia | lia | lia | lia]|].
  split; [apply H7; lia|]. split; [exact TB|]. split; [exact FI|].
  split; [eapply rng_sub; [exact FK | lia | lia]|].
  split; [eapply rng_sub; [exact FO | lia | lia]|].
  eapply wsr_subK; [exact FOw | lia | lia | lia].
Qed.

Lemma call_adlA : forall regs m1 m X (bs : list byte) (ra' : word),
  DI m1 m X -> AF m -> ret_ok ra' ->
  rdn s6a_segs m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))) (length bs) = Some bs ->
  0 < Z.of_nat (length bs) < 2 ^ 32 -> Z.of_nat (length (cs_out_rev (ds_strm X))) + Z.of_nat (length bs) <= OLEN0 + AV0 ->
  adler_canon (cs_adler (ds_strm X)) -> 0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw (cs_adler (ds_strm X)) ->
  getr regs 11 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) -> getr regs 12 = zw (Z.of_nat (length bs)) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_adler32) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ getr R 10 = zw (adler32_upd (cs_adler (ds_strm X)) (bZ bs))
    /\ (forall r : reg, reg_in r ck_clob6a = false -> getr R r = getr regs r)
    /\ agree_out [(SP - ADLER_FR6A, ADLER_FR6A)] m m' /\ (forall x, m x <> None -> m' x <> None).
Proof.
  intros regs m1 m X bs ra' HDI HAF Hret Hrd Hn Hon Hcan Had P1 P2 P10 P11 P12.
  destruct (ck_facts m1 m X (Z.of_nat (length bs)) HDI HAF ltac:(lia) Hon ADLER_FR6A ltac:(unfold ADLER_FR6A; lia))
    as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & _ & B12 & B13 & B14 & B15).
  destruct (ADLERF RNG m regs (cs_adler (ds_strm X)) _ bs SP ra' Hrd Had Hcan B1 ltac:(lia) B2 B3 B4 B5 B6 B7 B8 B9
              (fun _ => B10) Hret P1 P2 P10 P11 P12 B12 B13 B14 (fun _ => B15))
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HGR' & HMI' & HSK').
  replace (zw A6A_ADLER32) with ((waddr! AddrA.f_adler32) : word) in Hms by (apply bv_eq; reflexivity).
  exists R, m'. split; [exact Hms|].
  split.
  { change (reg_get R 10 = zw (adler32_upd (cs_adler (ds_strm X)) (bZ bs))). rewrite R10. unfold adler32_upd.
    pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & _ & _ & HOUT & _).
    rewrite (adler32_z_spec_canon _ _ bs Hcan) by lia. reflexivity. }
  split; [exact Hfr|]. split; [| exact HGR'].
  apply (stk_out_tighten _ _ SP ADLER_FR6A Hag B9 HSK'); unfold ADLER_FR6A, HIGHMEM_LO in *; lia.
Qed.

Lemma call_crcA : forall regs m1 m X (bs : list byte) (ra' : word),
  DI m1 m X -> AF m -> ret_ok ra' ->
  rdn s6a_segs m (zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X))))) (length bs) = Some bs ->
  0 < Z.of_nat (length bs) < 2 ^ 32 -> Z.of_nat (length (cs_out_rev (ds_strm X))) + Z.of_nat (length bs) <= OLEN0 + AV0 ->
  0 <= cs_adler (ds_strm X) < 2 ^ 64 ->
  getr regs 1 = ra' -> getr regs 2 = zw SP -> getr regs 10 = zw (cs_adler (ds_strm X)) ->
  getr regs 11 = zw (OUTB + Z.of_nat (length (cs_out_rev (ds_strm X)))) -> getr regs 12 = zw (Z.of_nat (length bs)) ->
  exists R m',
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_crc32) : word) m s6a_rom) (mkst R ra' m' s6a_rom)
    /\ getr R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (bZ bs))
    /\ (forall r : reg, reg_in r ck_clob6a = false -> getr R r = getr regs r)
    /\ agree_out [(SP - CRC_FR6A, CRC_FR6A)] m m' /\ (forall x, m x <> None -> m' x <> None).
Proof.
  intros regs m1 m X bs ra' HDI HAF Hret Hrd Hn Hon Had P1 P2 P10 P11 P12.
  destruct (ck_facts m1 m X (Z.of_nat (length bs)) HDI HAF ltac:(lia) Hon CRC_FR6A ltac:(unfold CRC_FR6A; lia))
    as (B1 & B2 & B3 & B4 & B5 & B6 & B7 & B8 & B9 & B10 & B11 & B12 & B13 & B14 & B15).
  destruct (CRCF RNG m regs (cs_adler (ds_strm X)) _ bs SP ra' Hrd Had B1 ltac:(lia) B2 B3 B4 B5 B6 B7 B8 B11 B9
              (fun _ => B10) Hret P1 P2 P10 P11 P12 B12 B13 B14 (fun _ => B15) HTABF)
    as (R & m' & Hms & R10 & R2 & Hfr & Hag & HGR' & HMI' & HSK').
  replace (zw A6A_CRC32) with ((waddr! AddrA.f_crc32) : word) in Hms by (apply bv_eq; reflexivity).
  exists R, m'. split; [exact Hms|].
  split; [change (reg_get R 10 = zw (crc32_upd (cs_adler (ds_strm X)) (bZ bs))); rewrite R10; reflexivity|].
  split; [exact Hfr|]. split; [| exact HGR'].
  apply (stk_out_tighten _ _ SP CRC_FR6A Hag B9 HSK'); unfold CRC_FR6A, HIGHMEM_LO in *; lia.
Qed.

(* read_buf's z_stream changes leave the output alone, and rbpost emits len bytes *)
Lemma rbx_cs_outA : forall st w n, cs_out_rev (rbx_csA st w n) = cs_out_rev st.
Proof. intros st w n. unfold rbx_csA, rb_ioA. cbv zeta. destruct (w =? 1); [| destruct (w =? 2)]; reflexivity. Qed.

Lemma rb_olenA : forall Y len, 0 <= ds_wrap Y <= 2 -> 0 < len <= cs_avail_in (ds_strm Y) ->
  Z.of_nat (length (cs_out_rev (ds_strm (rbpost Y len)))) = Z.of_nat (length (cs_out_rev (ds_strm Y))) + len.
Proof.
  intros Y len Hw Hn. rewrite (rbpost_eqA Y len Hw Hn). cbv zeta. cbn [ds_strm set_strm].
  unfold cs_emit. cbn [cs_out_rev cset_total_out cset_avail_out cset_out_rev].
  rewrite rbx_cs_outA, List.rev_append_rev, length_app, length_rev.
  unfold arr_slice. rewrite arr_slice_nat_length. lia.
Qed.


(** * The state the tail leaves against the model's rbpost *)
Lemma rb_state_eq : forall Y len st2,
  0 <= ds_wrap Y <= 2 -> 0 < len <= cs_avail_in (ds_strm Y) -> cs_input (ds_strm Y) = cs_input (ds_strm ds) ->
  let st1 := cset_avail_in (ds_strm Y) (cs_avail_in (ds_strm Y) - len) in
  let bytes := arr_slice (cs_input (ds_strm Y)) (cs_next_in (ds_strm Y)) len in
  st2 = (if ds_wrap Y =? 1 then cset_adler st1 (adler32_upd (cs_adler st1) bytes)
         else if ds_wrap Y =? 2 then cset_adler st1 (crc32_upd (cs_adler st1) bytes) else st1) ->
  let Y2 := set_strm Y st2 in
  let Y2' := set_strm Y2 (rb_ioA (ds_strm Y2) len) in
  set_strm Y2' (cset_total_out (cset_avail_out (cs_emit (ds_strm Y2') (arr_slice (cs_input (ds_strm ds)) (cs_next_in (ds_strm Y2)) len))
                                               (cs_avail_out (ds_strm Y2') - len))
                               (wrap64 (cs_total_out (ds_strm Y2') + len)))
  = rbpost Y len.
Proof.
  intros Y len st2 Hw Hn Ein st1 bytes Est2 Y2 Y2'. rewrite (rbpost_eqA Y len Hw Hn). cbv zeta.
  subst Y2' Y2 st2 bytes st1. unfold rbx_csA. cbv zeta. rewrite <- Ein. rewrite !ss_ssA.
  destruct (ds_wrap Y =? 1); [| destruct (ds_wrap Y =? 2)]; reflexivity.
Qed.

(** * The inline read_buf as one piece: +0x638 -> +0x184, against rbpost (U: DeflStored6u_3.tc_c). zlib 1.4
    (mmap-port           ): len comes in s2; the walk's frame [SP, sp) is left alone (TOPA), which carries the loop's
    spills (left at SP + 168, len at SP + 192, last at SP + 200) *)
Theorem rbA : forall regs (regs0 : bvmap 5 word) m1 m Y len,
  DI m1 m Y -> AF m -> SPLA m -> FRMSA m regs0 -> HREGSA regs -> getr regs 18 = zw len ->
  0 < len < 65536 -> len <= cs_avail_in (ds_strm Y) < 2 ^ 32 -> len <= cs_avail_out (ds_strm Y) < 2 ^ 32 ->
  0 <= cs_next_in (ds_strm Y) -> cs_next_in (ds_strm Y) + len <= arr_len (cs_input (ds_strm ds)) ->
  0 <= ds_wrap Y <= 2 -> (ds_wrap Y = 1 -> adler_canon (cs_adler (ds_strm Y))) -> 0 <= cs_adler (ds_strm Y) < 2 ^ 64 ->
  0 <= cs_total_in (ds_strm Y) < 2 ^ 64 -> 0 <= cs_total_out (ds_strm Y) < 2 ^ 64 ->
  (forall j, 0 <= j < arr_len (cs_input (ds_strm ds)) -> 0 <= arr_get (cs_input (ds_strm ds)) j < 256) ->
  exists R M m1',
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_stored + 0x638)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_stored + 0x184)) : word) M s6a_rom)
    /\ DI m1' M (rbpost Y len) /\ AF M /\ SPLA M /\ FRMSA M regs0 /\ DStA6a_4.TOPA sp m M /\ HREGSA R
    /\ agree_out (DeflKit6a.GDo S p zp ds sp K FR (ds_strm (rbpost Y len))) m1 m1' /\ K34A regs R.
Proof.
  intros regs regs0 m1 m Y len HDI HAF HSPL HFRM HRG P18 Hl Hai Hav Hni Hnl Hw Hcan Had Hti Hto Hib.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dsh_K _ _ _ _ _ _ _ _ _ _ _ HH) as HKF. pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI.
  pose proof (dka_fr _ _ _ _ _ _ _ _ _ _ _ HA) as HFK.
  unfold HIGHMEM_LO, DSTORED_FRAME6a, DSTORED_FR6a in *.
  pose proof HRG as (Q27 & Q25 & Q23 & Q9 & Q26 & Q24 & Q20 & Q2).
  pose proof HDI as (_ & (_ & _ & _ & Zs & _ & _ & _ & HC) & _). pose proof HC as (Lw & Lp & Lh & Ein & Eout & Hao & Hol).
  apartF 0%nat 7%nat A07. apartF 6%nat 7%nat A67. unfold zsl_SIZE in Hstrm.
  (* +0x638: avail_in -= len, to the copy *)
  destruct (rb0A regs m1 m Y len HDI HAF HSPL HRG P18 Hl Hai Hni Hnl)
    as (R1 & Hms1 & A10 & A11 & A12 & A1 & A22 & A8 & A19 & A21 & A9 & Hfr1).
  set (st1 := cset_avail_in (ds_strm Y) (cs_avail_in (ds_strm Y) - len)).
  set (M1 := wbytes m (zw (strm + 8)) (Z_to_le_bytes 4 (cs_avail_in (ds_strm Y) - len))) in *.
  assert (HDI1 : DI m1 M1 (set_strm Y st1)).
  { apply (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH m1 m Y st1 8 4%nat _ HDI
             (zsl_upd_avail_in s6a_segs m strm zp S (ds_strm Y) _ Zs ltac:(lia) ltac:(unfold zsl_SIZE; lia)));
      subst st1; cbn; try reflexivity; lia. }
  assert (AG1 : agree_out [(strm, 112)] m M1) by (subst M1; strm_agree).
  pose proof (AF_strm_agree m M1 HAF AG1) as HAF1. pose proof (top_strm m M1 AG1) as T1.
  (* __asan_memcpy(next_out, next_in, len) *)
  pose (n := Z.to_nat len). assert (EL : len = Z.of_nat n) by (unfold n; lia).
  destruct (call_amci R1 m1 M1 (set_strm Y st1) n ((waddr! (AddrA.f_deflate_stored + 0x6c8)) : word) SP
              HDI1 HAF1 ltac:(apply ret_ok_even; reflexivity) ltac:(subst st1; cbn; lia) ltac:(subst st1; cbn; lia)
              ltac:(subst st1; cbn; lia) ltac:(lia) ltac:(unfold AM_STK, DSTORED_FRAME6a, DSTORED_FR6a; lia)
              A1 ltac:(rewrite (Hfr1 2%bv eq_refl); exact Q2) A10 A11 ltac:(rewrite A12, EL; reflexivity) ltac:(lia))
    as (R2 & M2 & Hms2 & Hag2 & C10 & C2 & Hfr2 & HGR2).
  set (OL := OUTB + Z.of_nat (length (cs_out_rev (ds_strm Y)))) in *.
  set (bs := fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm Y)) n).
  set (M2o := wbytes M1 (zw OL) bs).
  assert (Hag2' : agree_out [(SP - AM_STK, AM_STK)] M2o M2) by exact Hag2.
  assert (LB : Z.of_nat (length bs) = len) by (subst bs; rewrite fbytes_length; lia).
  assert (HDIo : DI M2o M2o (set_strm Y st1)).
  { exact (DI_out_self _ _ _ _ _ _ _ _ _ _ _ HH m1 M1 (set_strm Y st1) bs HDI1 ltac:(subst st1; cbn; lia)). }
  assert (HAFo : AF M2o) by exact (AF_wbytes_out _ _ _ _ _ _ _ _ _ _ _ HA M1 OL bs HAF1 ltac:(lia) ltac:(lia)).
  assert (WIN : forall x, in_franges [(SP - AM_STK, AM_STK)] x -> sp - K <= x < sp - FR)
    by (intros x [Hx|[]]; unfold AM_STK, DSTORED_FRAME6a, DSTORED_FR6a in *; lia).
  assert (HG2 : forall x, M2o x <> None -> M2 x <> None).
  { intros x Hx. destruct (in_franges_dec [(SP - AM_STK, AM_STK)] (bv_unsigned x)) as [Hin|Hout].
    - apply HGR2. subst M2o. cbn in Hin. unfold AM_STK in Hin.
      rewrite (wbytes_inside M1 OL bs x) in Hx; [exact Hx | lia | lia | lia].
    - rewrite (Hag2' x Hout). exact Hx. }
  assert (HDI2 : DI M2o M2 (set_strm Y st1)).
  { apply (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA M2o M2o M2 _ _ HDIo Hag2' WIN); [| exact HG2].
    pose proof HDIo as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF3 & _) & _) & _).
    unfold DSTORED_FRAME6a, DSTORED_FR6a in MF3. intros x [Hin|[]]. apply MF3. unfold AM_STK in Hin. lia. }
  assert (HAF2 : AF M2).
  { apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA _ (ds_strm (set_strm Y st1)) M2o M2 HAFo Hag2'); [| subst st1; cbn; lia].
    intros x Hx. specialize (WIN x Hx). unfold DeflKit6a.GDo. cbn [in_franges].
    unfold DSTORED_FRAME6a, DSTORED_FR6a in *. left. lia. }
  assert (T2 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M2 a w v).
  { intros a w v Ha0 Ha1 Hc.
    apply (top_agreeA _ _ _ Hag2'); [intros x [Hx|[]]; cbn in Hx; unfold AM_STK in Hx; lia | lia | lia |].
    subst M2o. apply cell_write_other; [exact (T1 a w v Ha0 Ha1 Hc) | lia | lia | lia | lia | lia]. }
  assert (HSPL2 : SPLA M2) by exact (SPLA_top m M2 HSPL T2).
  assert (Hcl2 : cells s6a_segs M2 OL 1 1 len (fun i => bnth bs (Z.to_nat i))).
  { pose proof (memcpy_dst_cells6a M1 OL bs ltac:(lia) ltac:(lia)) as Cn. rewrite LB in Cn.
    apply (cells_agree_out s6a_segs _ M2o M2 OL 1 1 len _ Hag2'); [| lia | lia | lia | exact Cn].
    intros x Hx [Hin|[]]. cbn in Hin. unfold AM_STK in Hin. lia. }
  assert (Hrd2 : rdn s6a_segs M2 (zw OL) (length bs) = Some bs).
  { rewrite (rdn_agree_out s6a_segs _ M2o M2 OL (length bs) Hag2'); [| intros x Hx [Hin|[]]; cbn in Hin; unfold AM_STK in Hin; lia
                                                            | lia | lia].
    subst M2o. pose proof (rdn_wbytes_hit s6a_segs bs M1 (zw OL)) as H.
    rewrite u_zw_small in H by lia. apply H. lia. }
  assert (HRB2 : DStA6a_9.RBR S p sp R2 len).
  { unfold DStA6a_9.RBR. rewrite (Hfr2 22%bv eq_refl), (Hfr2 19%bv eq_refl), (Hfr2 21%bv eq_refl), (Hfr2 9%bv eq_refl),
      (Hfr2 27%bv eq_refl), (Hfr2 25%bv eq_refl), (Hfr2 23%bv eq_refl), (Hfr2 26%bv eq_refl), (Hfr2 18%bv eq_refl).
    rewrite (Hfr1 27%bv eq_refl), (Hfr1 25%bv eq_refl), (Hfr1 23%bv eq_refl), (Hfr1 26%bv eq_refl), (Hfr1 18%bv eq_refl).
    repeat split; assumption. }
  assert (EbZ : bZ bs = arr_slice (cs_input (ds_strm Y)) (cs_next_in (ds_strm Y)) len).
  { subst bs. rewrite bZ_fbytes_slice; [| intros i Hi; apply Hib; lia].
    unfold arr_slice. rewrite Ein. reflexivity. }
  (* the base memory's change: the avail_in store and the copied bytes, both inside the final GDo *)
  assert (AGM : agree_out (DeflKit6a.GDo S p zp ds sp K FR (ds_strm (rbpost Y len))) m1 M2o).
  { pose proof (rb_olenA Y len Hw ltac:(lia)) as Eol.
    pose proof HDI as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & HAGm & _ & _) & _) & _).
    unfold DeflKit6a.GDo, DSTORED_FRAME6a, DSTORED_FR6a in *.
    apply (agree_out_trans _ m1 M1 M2o).
    - apply (agree_out_trans _ m1 m M1).
      + eapply agree_out_weaken; [exact HAGm|]. intros x Hx. cbn [in_franges] in Hx |- *. rewrite Eol. lia.
      + eapply agree_out_weaken; [exact AG1|]. intros x [Hx|[]]. cbn [in_franges]. unfold zsl_SIZE in *. lia.
    - subst M2o. apply agree_out_wbytes; [apply agree_out_refl | lia | lia |].
      intros x Hx. cbn [in_franges]. rewrite Eol. lia. }

  (* the frame, AF and the copied bytes across a checksum's frame below SP *)
  assert (CKT : forall (FRc : Z) M3, 0 < FRc <= 160 -> agree_out [(SP - FRc, FRc)] M2 M3 ->
                (forall x, M2 x <> None -> M3 x <> None) ->
                DI M2o M3 (set_strm Y st1) /\ AF M3 /\ SPLA M3
                /\ (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M3 a w v)
                /\ cells s6a_segs M3 OL 1 1 len (fun i => bnth bs (Z.to_nat i))).
  { intros FRc M3 HFc Hag3 HGR3.
    assert (WINc : forall x, in_franges [(SP - FRc, FRc)] x -> sp - K <= x < sp - FR)
      by (intros x [Hx|[]]; unfold DSTORED_FRAME6a, DSTORED_FR6a in *; lia).
    assert (T3 : forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs M3 a w v).
    { intros a w v Ha0 Ha1 Hc. apply (top_agreeA _ _ _ Hag3); [intros x [Hx|[]]; cbn in Hx; lia | lia | lia |].
      exact (T2 a w v Ha0 Ha1 Hc). }
    split.
    { apply (DI_agree6a ROM mem S p zp ds flush ra sp K FR HA M2o M2 M3 _ _ HDI2 Hag3 WINc); [| exact HGR3].
      pose proof HDI2 as (_ & (_ & _ & _ & _ & _ & _ & (_ & _ & _ & MF3 & _) & _) & _).
      unfold DSTORED_FRAME6a, DSTORED_FR6a in MF3. intros x [Hin|[]]. apply MF3. lia. }
    split.
    { apply (AF_agree _ _ _ _ _ _ _ _ _ _ _ HA _ (ds_strm (set_strm Y st1)) M2 M3 HAF2 Hag3); [| subst st1; cbn; lia].
      intros x Hx. specialize (WINc x Hx). unfold DeflKit6a.GDo. cbn [in_franges].
      unfold DSTORED_FRAME6a, DSTORED_FR6a in *. left. lia. }
    split; [exact (SPLA_top m M3 HSPL T3)|]. split; [exact T3|].
    apply (cells_agree_out s6a_segs _ M2 M3 OL 1 1 len _ Hag3); [| lia | lia | lia | exact Hcl2].
    intros x Hx [Hin|[]]. cbn in Hin. lia. }
  (* the tail's DI against rbpost, from the memory before the tail's stores *)
  assert (FIN : forall MB st2, DI M2o MB (set_strm Y st2) ->
                cells s6a_segs MB OL 1 1 len (fun i => bnth bs (Z.to_nat i)) ->
                cs_next_in st2 = cs_next_in (ds_strm Y) -> cs_total_in st2 = cs_total_in (ds_strm Y) ->
                cs_out_rev st2 = cs_out_rev (ds_strm Y) -> cs_avail_out st2 = cs_avail_out (ds_strm Y) ->
                cs_total_out st2 = cs_total_out (ds_strm Y) ->
                st2 = (if ds_wrap Y =? 1 then cset_adler st1 (adler32_upd (cs_adler st1)
                         (arr_slice (cs_input (ds_strm Y)) (cs_next_in (ds_strm Y)) len))
                       else if ds_wrap Y =? 2 then cset_adler st1 (crc32_upd (cs_adler st1)
                         (arr_slice (cs_input (ds_strm Y)) (cs_next_in (ds_strm Y)) len)) else st1) ->
                DI M2o (rb_tower MB (set_strm Y st2) len) (rbpost Y len)).
  { intros MB st2 HDB HcB E1 E2 E3 E4 E5 Est2.
    assert (HcB' : cells s6a_segs MB (OUTB + Z.of_nat (length (cs_out_rev (ds_strm (set_strm Y st2))))) 1 1 len
                     (fun i => bnth (fbytes (arr_get (cs_input (ds_strm ds))) (cs_next_in (ds_strm (set_strm Y st2)))
                                      (Z.to_nat len)) (Z.to_nat i))).
    { cbn [ds_strm set_strm]. rewrite E3, E1. exact HcB. }
    pose proof (rbtower_DI M2o MB (set_strm Y st2) len HDB HcB' ltac:(lia)) as HT. cbv zeta in HT.
    specialize (HT ltac:(cbn [ds_strm set_strm]; lia) ltac:(cbn [ds_strm set_strm]; lia) ltac:(cbn [ds_strm set_strm]; lia)
                   ltac:(cbn [ds_strm set_strm]; lia) ltac:(cbn [ds_strm set_strm]; lia)).
    eapply DI_eqst; [exact HT|].
    exact (rb_state_eq Y len st2 Hw ltac:(lia) Ein Est2). }
  (* the final memory's AF and frame from the memory before the tail's z_stream stores *)
  assert (ENDM : forall MB st2,
                 (forall a (w : nat) v, SP <= a -> a + Z.of_nat w <= sp -> cell s6a_segs m a w v -> cell s6a_segs MB a w v) ->
                 AF MB -> SPLA MB -> FRMSA MB regs0 ->
                 AF (rb_tower MB (set_strm Y st2) len) /\ SPLA (rb_tower MB (set_strm Y st2) len)
                 /\ FRMSA (rb_tower MB (set_strm Y st2) len) regs0 /\ DStA6a_4.TOPA sp m (rb_tower MB (set_strm Y st2) len)).
  { intros MB st2 TB HAFB HSPLB HFRMB.
    assert (AGT : agree_out [(strm, 112)] MB (rb_tower MB (set_strm Y st2) len))
      by (unfold DStA6a_9.rb_tower; cbv zeta; strm_agree).
    pose proof (top_strm _ _ AGT) as T5.
    split; [exact (AF_strm_agree _ _ HAFB AGT)|]. split; [exact (SPLA_top _ _ HSPLB T5)|].
    split; [exact (FRMSA_top _ _ regs0 HFRMB T5)|].
    intros a w v Ha0 Ha1 Hc. exact (T5 a w v Ha0 Ha1 (TB a w v Ha0 Ha1 Hc)). }
  assert (HFRM2 : FRMSA M2 regs0) by exact (FRMSA_top m M2 regs0 HFRM T2).
  destruct (Z.eqb_spec (ds_wrap Y) 1) as [W1|W1]; [| destruct (Z.eqb_spec (ds_wrap Y) 2) as [W2|W2]].
  - (* wrap 1: adler32 *)
    destruct (rb1A R2 M2o M2 (set_strm Y st1) len HDI2 HAF2 HSPL2 HRB2
                ltac:(rewrite (Hfr2 8%bv eq_refl); exact A8) Hl ltac:(left; exact W1) Had)
      as (R3 & Hms3 & B10 & B11 & B12 & B1 & B24 & B20 & Hfr3).
    assert (Epc : DStA6a_9.rb1_pc (ds_wrap (set_strm Y st1)) = ((waddr! AddrA.f_adler32) : word))
      by (unfold DStA6a_9.rb1_pc; change (ds_wrap (set_strm Y st1)) with (ds_wrap Y); rewrite W1; reflexivity).
    assert (Era : DStA6a_9.rb1_ra (ds_wrap (set_strm Y st1)) = ((waddr! (AddrA.f_deflate_stored + 0x734)) : word))
      by (unfold DStA6a_9.rb1_ra; change (ds_wrap (set_strm Y st1)) with (ds_wrap Y); rewrite W1; reflexivity).
    rewrite Epc in Hms3. rewrite Era in B1.
    destruct (call_adlA R3 M2o M2 (set_strm Y st1) bs ((waddr! (AddrA.f_deflate_stored + 0x734)) : word) HDI2 HAF2
                ltac:(apply ret_ok_even; reflexivity) Hrd2 ltac:(lia)
                ltac:(change (cs_out_rev (ds_strm (set_strm Y st1))) with (cs_out_rev (ds_strm Y)); lia)
                (Hcan W1) Had B1 ltac:(rewrite (Hfr3 2%bv eq_refl); exact C2) B10 B11 ltac:(rewrite LB; exact B12))
      as (R4 & M3 & Hms4 & D10 & Hfr4 & Hag4 & HGR4).
    destruct (CKT ADLER_FR6A M3 ltac:(unfold ADLER_FR6A; lia) Hag4 HGR4) as (HDI3 & HAF3 & HSPL3 & T3 & Hcl3).
    set (v := adler32_upd (cs_adler (ds_strm (set_strm Y st1))) (bZ bs)) in *.
    pose proof (adler32_model_canon (cs_adler (ds_strm (set_strm Y st1))) (bZ bs)) as ((V0 & V1) & _).
    assert (Hv : 0 <= v < 2 ^ 64) by (unfold v, adler32_upd; lia).
    assert (HRB4 : DStA6a_9.RBR S p sp R4 len).
    { unfold DStA6a_9.RBR. rewrite !Hfr4 by reflexivity. rewrite !Hfr3 by reflexivity. exact HRB2. }
    destruct (rbt1aA R4 M2o M3 (set_strm Y st1) len v HDI3 HAF3 HSPL3 HRB4 D10
                ltac:(rewrite (Hfr4 24%bv eq_refl); exact B24) ltac:(rewrite (Hfr4 20%bv eq_refl); exact B20) Hl Hv
                ltac:(subst st1; cbn; lia) ltac:(subst st1; cbn; lia) ltac:(subst st1; cbn; lia)
                ltac:(subst st1; cbn; lia) ltac:(subst st1; cbn; lia))
      as (R5 & Hms5 & HRG5 & K5).
    pose proof HDI3 as (_ & (_ & _ & _ & Zs3 & _) & _).
    pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH M2o M3 (set_strm Y st1) (cset_adler st1 v) 96 8%nat v HDI3
                  (zsl_upd_adler s6a_segs M3 strm zp S (ds_strm (set_strm Y st1)) v Zs3 ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                  ltac:(reflexivity) ltac:(reflexivity) ltac:(subst st1; cbn; lia) ltac:(subst st1; cbn; lia)
                  ltac:(lia) ltac:(lia)) as HDI4.
    rewrite ss_ssA in HDI4.
    assert (Hcl4 : cells s6a_segs (wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v)) OL 1 1 len (fun i => bnth bs (Z.to_nat i))).
    { apply cells_write_other; rewrite ?length_Z_to_le_bytes; [exact Hcl3 | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]. }
    pose proof (FIN _ (cset_adler st1 v) HDI4 Hcl4 ltac:(subst st1; reflexivity) ltac:(subst st1; reflexivity)
                  ltac:(subst st1; reflexivity) ltac:(subst st1; reflexivity) ltac:(subst st1; reflexivity)
                  ltac:(unfold v; rewrite EbZ; reflexivity)) as HF5.
    assert (AF3a : AF (wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v)))
      by (apply (AF_strm_agree M3); [exact HAF3 | strm_agree]).
    assert (AG3a : agree_out [(strm, 112)] M3 (wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v))) by strm_agree.
    pose proof (top_strm _ _ AG3a) as T3a.
    destruct (ENDM (wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v)) (cset_adler st1 v)
                (fun a w vv H0 H1 Hc => T3a a w vv H0 H1 (T3 a w vv H0 H1 Hc)) AF3a
                (SPLA_top _ _ HSPL3 T3a) (FRMSA_top _ _ regs0 (FRMSA_top m M3 regs0 HFRM T3) T3a))
      as (EA & ES & EF & EC).
    exists R5, (rb_tower (wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v)) (set_strm Y (cset_adler st1 v)) len), M2o.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|]; eapply mstepsF_trans; [exact Hms3|];
            eapply mstepsF_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HF5|]. split; [exact EA|]. split; [exact ES|]. split; [exact EF|]. split; [exact EC|].
    split; [exact HRG5|]. split; [exact AGM | k34A_chain].
  - (* wrap 2: crc32 *)
    destruct (rb1A R2 M2o M2 (set_strm Y st1) len HDI2 HAF2 HSPL2 HRB2
                ltac:(rewrite (Hfr2 8%bv eq_refl); exact A8) Hl ltac:(right; exact W2) Had)
      as (R3 & Hms3 & B10 & B11 & B12 & B1 & B24 & B20 & Hfr3).
    assert (Epc : DStA6a_9.rb1_pc (ds_wrap (set_strm Y st1)) = ((waddr! AddrA.f_crc32) : word))
      by (unfold DStA6a_9.rb1_pc; change (ds_wrap (set_strm Y st1)) with (ds_wrap Y); rewrite W2; reflexivity).
    assert (Era : DStA6a_9.rb1_ra (ds_wrap (set_strm Y st1)) = ((waddr! (AddrA.f_deflate_stored + 0x778)) : word))
      by (unfold DStA6a_9.rb1_ra; change (ds_wrap (set_strm Y st1)) with (ds_wrap Y); rewrite W2; reflexivity).
    rewrite Epc in Hms3. rewrite Era in B1.
    destruct (call_crcA R3 M2o M2 (set_strm Y st1) bs ((waddr! (AddrA.f_deflate_stored + 0x778)) : word) HDI2 HAF2
                ltac:(apply ret_ok_even; reflexivity) Hrd2 ltac:(lia)
                ltac:(change (cs_out_rev (ds_strm (set_strm Y st1))) with (cs_out_rev (ds_strm Y)); lia)
                Had B1 ltac:(rewrite (Hfr3 2%bv eq_refl); exact C2) B10 B11 ltac:(rewrite LB; exact B12))
      as (R4 & M3 & Hms4 & D10 & Hfr4 & Hag4 & HGR4).
    destruct (CKT CRC_FR6A M3 ltac:(unfold CRC_FR6A; lia) Hag4 HGR4) as (HDI3 & HAF3 & HSPL3 & T3 & Hcl3).
    set (v := crc32_upd (cs_adler (ds_strm (set_strm Y st1))) (bZ bs)) in *.
    pose proof (crc32_upd_range (cs_adler (ds_strm (set_strm Y st1))) (bZ bs) (proj1 (Forall_forall _ _) (bZ_range bs))) as Vr.
    assert (Hv : 0 <= v < 2 ^ 64) by (unfold v; lia).
    assert (HRB4 : DStA6a_9.RBR S p sp R4 len).
    { unfold DStA6a_9.RBR. rewrite !Hfr4 by reflexivity. rewrite !Hfr3 by reflexivity. exact HRB2. }
    destruct (rbt1bA R4 M2o M3 (set_strm Y st1) len v HDI3 HAF3 HSPL3 HRB4 D10
                ltac:(rewrite (Hfr4 24%bv eq_refl); exact B24) ltac:(rewrite (Hfr4 20%bv eq_refl); exact B20) Hl Hv
                ltac:(subst st1; cbn; lia) ltac:(subst st1; cbn; lia) ltac:(subst st1; cbn; lia)
                ltac:(subst st1; cbn; lia) ltac:(subst st1; cbn; lia))
      as (R5 & Hms5 & HRG5 & K5).
    pose proof HDI3 as (_ & (_ & _ & _ & Zs3 & _) & _).
    pose proof (DI_st_strm _ _ _ _ _ _ _ _ _ _ _ HH M2o M3 (set_strm Y st1) (cset_adler st1 v) 96 8%nat v HDI3
                  (zsl_upd_adler s6a_segs M3 strm zp S (ds_strm (set_strm Y st1)) v Zs3 ltac:(lia) ltac:(unfold zsl_SIZE; lia))
                  ltac:(reflexivity) ltac:(reflexivity) ltac:(subst st1; cbn; lia) ltac:(subst st1; cbn; lia)
                  ltac:(lia) ltac:(lia)) as HDI4.
    rewrite ss_ssA in HDI4.
    assert (Hcl4 : cells s6a_segs (wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v)) OL 1 1 len (fun i => bnth bs (Z.to_nat i))).
    { apply cells_write_other; rewrite ?length_Z_to_le_bytes; [exact Hcl3 | cbn; lia | lia | lia | lia | cbn; lia | cbn; lia]. }
    pose proof (FIN _ (cset_adler st1 v) HDI4 Hcl4 ltac:(subst st1; reflexivity) ltac:(subst st1; reflexivity)
                  ltac:(subst st1; reflexivity) ltac:(subst st1; reflexivity) ltac:(subst st1; reflexivity)
                  ltac:(unfold v; rewrite EbZ; reflexivity))
      as HF5.
    assert (AF3a : AF (wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v)))
      by (apply (AF_strm_agree M3); [exact HAF3 | strm_agree]).
    assert (AG3a : agree_out [(strm, 112)] M3 (wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v))) by strm_agree.
    pose proof (top_strm _ _ AG3a) as T3a.
    destruct (ENDM (wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v)) (cset_adler st1 v)
                (fun a w vv H0 H1 Hc => T3a a w vv H0 H1 (T3 a w vv H0 H1 Hc)) AF3a
                (SPLA_top _ _ HSPL3 T3a) (FRMSA_top _ _ regs0 (FRMSA_top m M3 regs0 HFRM T3) T3a))
      as (EA & ES & EF & EC).
    exists R5, (rb_tower (wbytes M3 (zw (strm + 96)) (Z_to_le_bytes 8 v)) (set_strm Y (cset_adler st1 v)) len), M2o.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2|]; eapply mstepsF_trans; [exact Hms3|];
            eapply mstepsF_trans; [exact Hms4 | exact Hms5]|].
    split; [exact HF5|]. split; [exact EA|]. split; [exact ES|]. split; [exact EF|]. split; [exact EC|].
    split; [exact HRG5|]. split; [exact AGM | k34A_chain].
  - (* wrap 0: no checksum *)
    destruct (rbt0A R2 M2o M2 (set_strm Y st1) len HDI2 HAF2 HSPL2 HRB2
                ltac:(rewrite (Hfr2 20%bv eq_refl), (Hfr1 20%bv eq_refl); exact Q20)
                ltac:(rewrite (Hfr2 24%bv eq_refl), (Hfr1 24%bv eq_refl); exact Q24) Hl W1 W2 Hw
                ltac:(subst st1; cbn; lia) ltac:(subst st1; cbn; lia) ltac:(subst st1; cbn; lia)
                ltac:(subst st1; cbn; lia) ltac:(subst st1; cbn; lia))
      as (R3 & Hms3 & HRG3 & K3).
    pose proof (FIN _ st1 HDI2 Hcl2 ltac:(subst st1; reflexivity) ltac:(subst st1; reflexivity)
                  ltac:(subst st1; reflexivity) ltac:(subst st1; reflexivity) ltac:(subst st1; reflexivity)
                  ltac:(reflexivity)) as HF5.
    destruct (ENDM M2 st1 T2 HAF2 HSPL2 HFRM2) as (EA & ES & EF & EC).
    exists R3, (rb_tower M2 (set_strm Y st1) len), M2o.
    split; [eapply mstepsF_trans; [exact Hms1|]; eapply mstepsF_trans; [exact Hms2 | exact Hms3]|].
    split; [exact HF5|]. split; [exact EA|]. split; [exact ES|]. split; [exact EF|]. split; [exact EC|].
    split; [exact HRG3|]. split; [exact AGM | k34A_chain].
Qed.

End Walk.
End FXG.
