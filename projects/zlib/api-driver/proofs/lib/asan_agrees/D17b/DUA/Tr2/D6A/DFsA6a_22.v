(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 ac5486d645af530d7b7a21950f452147 *)
               
(* pc-inflate            (ASan deflate side, footprint form; the split of         the fast lz arm's first half):
   deflate_fast on the dsl ASan image, the composition, part 2: from the hash insert to the trip's exits, as        's
   DSlA6a_29 / DSlA6a_30 for deflate_slow. arm_exitF (an arm's end to       's EXITS: bf_exitF when bflush, else the
   loop head), dispF (f + 0x324's test, then DFsA6a_21's match or literal arm: DeflFast6u_M.fdisp), from_distF
   (f + 0x2f4: the longest_match test, the call through the Section hypothesis LMDIF, lmret_blk; DeflFast6u_M.st_lmf),
   from_insF (f + 0x1d4: INSERT_STRING, DeflSlow6_M_free.st_hash) and from_noinsF (lookahead 1 .. 2 after the fill).
   Kit: DFsA6a_1's (                    ). *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA Require AddrA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require Import DS6 CalleeKits6_free DeflSlow6_1_free DeflSlow6_2_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_3_free DeflSlow6_5_free DeflSlow6_6_free DeflSlow6_7_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesRodA6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_5b_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import
  SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux DSLayout ZSLayout FillWinMem TreeMem BitsModel BitsModel2
  RomRead TreesRod FlushBlockModel BitsLib BuildTreeLib DeflM STower.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.ZlibSpec.zmodel Require Import
  ZIface DeflateState Trees TreeModel SendModel DeflateLz DeflateBlk Deflate LmatchModel FillWinModel TreesTab.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require Mem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.LibA Require Import ExecF.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.E1 Require Import SymEx2F.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import StackA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DS6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DKBase6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TreesApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflBlkApi6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKit6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import ShadowSym. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import Callee6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import CalleeFk6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitA6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import TrSmallApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require Import DeflKitF6a.
Import ListNotations.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees Require KReplay.
Ltac2 kr_t_DFsA6a_22 () := KReplay.lz_vm "#$+iI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!u`=Z!sD/!tn24list00C<!tlT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DFsA6a_1=DFAST_FRAME6a!t%p:!t%'6a!vB25Logic3and00C9!tAT2E17BitsLib2BR!u&g6Segs6a8s6a_segs!{B>Z!zuI1!xerFdC56Stdlib6ZArith6BinInt1Z3mulC!{ir>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!}%82eq00!wBx_!y=$!t$r<ds_hash!t'%!{f;2l!sB=3sub!sC=ad!|d=6of_natC!#9t;lengthC8!uiT7CatExec6wbytes!#5WX:SymEx2Expr2zw!}Vq8dsh_roml!#8]hKBase6a;rom_local6a!ujY6MemRel5cell!vUZ8DSLayout8p!#36%K!xO;3nat!#8:-!sE71!{Xf6ZIface7arr_len!sxrget!vHb6p!#5V$!sldhead!slZZ!sl&;zsl_scalars!t_estrm!t_b9zsl_input!|:g<DeflBlkApi6a:zsl_outA!#Buh!~=,6RZmisc!s{q3CST!uyt5rod!#33a9!s7$_o!wgi!uf-GDo!tg`6mappedC!#G@7notK!#LeB2!#30l3arr!#=Rr8cs!|#&!t#r:cs_out_!#Bru<cs_avai!}-$!#Iz?!#IUq<region_facts!#@><pow!#A<=!#87b=p_pending_buf!#5oa6zp!}'$!sla5zp_inK!#PL;!wMr;BR_st_fram!#E%34Znat5Nat2Z9is_nonneg!wT<>pow_po!sN'!#H[74True00!sj<:pow!sf&K!#IC:1!#V|;:comparison!t2>7!sL%eK!#Wk@1I4!sg&9micromega:ZM!s1';!s|%!wF$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#[=<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!z1@CZ!sT$Checker_sou!wY?bool!#c8-!sF81!t@A=!t@0C!zI<4find!vgE3!#Nrqapart_ij!tg6;ZifyClasses;rew_iff_rev!#?b2Peano2lt!siB5mkrelI!#M/?0!#6==6inj_lt!y_I5!#R}YFillWinMem5!v8$!ub,5Lists7ListDef3nth!yN=pro!#c%X3D6S@!#FI,_free:zr_!#>#$sK!tAA1!#E1_Acells_write_other!#3sE5!sJF3!#8uA!#3F6!#8u:2!xnD5Psatz06!sOK!tLO!#6-E5!sIE7!{&I!#8:F6!#`>8or!#9@7!uv85!sOK7!#BtaA!#T4,!#Ac%!swa8zsl_SIZE!#L|78eq_ind_r!sD86!sD%!#`V<to_na!#KLs9!#KL$p!#Fa[TreesRodBtrees_rod_clear_wr!#8hf:!t-'6a3R!#SJZ7RomRead<wr_ok_!#c6^!sq':!sq%reflC!#yZ?;bv_unsigned!#I\qrom!sL%!#VZa@!s7$_out!v9`!st&>!st,!v<$!th`sub_franges_here!st`:in!ss'!#[%s7zrh_img!#5yE2!#5y75False!#=;[3DS68ds6!#4,$!#>#i3ZRFC>!zrg!#|9$223FXG4Walk=!z$%!#jg$S!xE`=!#\p$!zz'!#o/UStoreOk<!tb&grows".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
(* MemRel's cell / cells reads (Lmatch6aA.lma_cells_rd's text): the window's bytes, head's and prev's entries *)
Local Ltac dsl_cells_rd :=
  lazymatch goal with
  | |- exists bs, rdn ?sg ?m (zw ?a) ?n = Some bs /\ bytes_le_to_Z bs = ?v =>
      match goal with
      | H : cell sg m a n _ |- _ =>
          eapply (cell_read_at sg m a n _ v H); rewrite ?Z.mod_small by cells_range_auto;
          first [ lia | reflexivity | cbn [Z.of_nat Z.mul Pos.mul Pos.of_succ_nat]; reflexivity ]
      | H : cells sg m ?P 1 1%nat ?len ?f |- _ =>
          eapply (bytes_read_at sg m P len f (a - P) a v H);
            [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
      | H : cells sg m ?P 2 2%nat ?len ?f |- _ =>
          first
            [ lazymatch a with
              | ?Q + ?i * 2 ^ 1 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | change (2 ^ 1) with 2; lia | first [reflexivity | f_equal; lia] ]
              | ?Q + ?i * 2 =>
                  constr_eq Q P;
                  eapply (u16_read_at sg m P len f i a v H);
                    [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ]
              end
            | eapply (u16_read_at sg m P len f ((a - P) / 2) a v H);
                [ lia | cells_range_auto | lia | first [reflexivity | f_equal; lia] ] ]
      end
  end.
Local Ltac symex_read_hook ::= first [ sh_rd | dsl_cells_rd ].
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflFast6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_1.
Import DFsA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflFast6u_S.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require LmatchApi6a.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_5. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_21. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_30. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_31. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DFsA6a_32.
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.PropExec.FPState}.

Section Walk.
(* every block lemma takes the whole section (all variables and hypotheses) at the closing, so the composition names
   each as `<file>.<lemma> ROM mem S p zp ds flush ra sp RNG HA HF` *)
Local Set Default Proof Using "All".
Variable ROM : (word -> option byte) -> Prop.
Variables (mem : word -> option byte) (S : Z) (p : ds_ptrs) (zp : zs_ptrs) (ds : deflate_state) (flush : Z) (ra : word)
          (sp : Z) (RNG : footprint).
Local Abbreviation W := (p_window p).
Local Abbreviation PV := (p_prev p).
Local Abbreviation HD := (p_head p).
Local Abbreviation PB := (p_pending_buf p).
Local Abbreviation strm := (p_strm p).
Local Abbreviation ws := (ds_w_size ds).
Local Abbreviation hs := (ds_hash_size ds).
Local Abbreviation PBL := (ds_lit_bufsize ds * 4).
Local Abbreviation SP := (sp - 320).
Local Abbreviation K := DFAST_FRAME6a.
Local Abbreviation FR := DFAST_FR6a.
Hypothesis HA : DKHA ROM mem S p zp ds flush ra sp K FR.
Hypothesis HF : DKF RNG K S sp p zp ds.
(* the image's shadow: DKF's last conjunct since DeflKitF6a r2 (                ,               ) *)
Let HIS : rng RNG (shadow_of AddrA.img_lo) (shadow_of AddrA.img_hi - shadow_of AddrA.img_lo) := dkf_imgsh _ _ _ _ _ _ _ HF.
Let HH : DKH ROM mem S p zp ds flush ra sp K FR := dka_h _ _ _ _ _ _ _ _ _ _ _ HA.
Local Abbreviation DI := (DeflKit6a.DI ROM mem S p zp ds sp K FR).
Local Abbreviation AF := (AF6a S p zp ds sp K FR).
Let HL : ZRH6a K mem S sp p zp ds := dsh_L _ _ _ _ _ _ _ _ _ _ _ HH.
Let HWF : DWF ds := dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH.

(** * The footprint facts as the walk's accesses meet them *)
Lemma FRf : rng RNG (sp - 5040) 5040.
Proof. exact (proj1 (proj2 (dkf_open _ _ _ _ _ _ _ HF))). Qed.
Lemma FRi : rng RNG AddrA.img_lo (AddrA.img_hi - AddrA.img_lo).
Proof. exact (proj1 (dkf_open _ _ _ _ _ _ _ HF)). Qed.
Lemma FRs : rng RNG S 5968.
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & H & _). exact H. Qed.
Lemma FRw : rng RNG W (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & H & _). exact H. Qed.
Lemma FRv : rng RNG PV (2 * ws).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & H & _). exact H. Qed.
Lemma FRh : rng RNG HD (2 * hs).
Proof. pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & H & _). exact H. Qed.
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
Lemma FRwd : rng RNG (W / 2 ^ 3 + 2147450880) ((W + 2 * ws - 1) / 2 ^ 3 - W / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & HW & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG W (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRvd : rng RNG (PV / 2 ^ 3 + 2147450880) ((PV + 2 * ws - 1) / 2 ^ 3 - PV / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & HPV & _).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  exact (wsr_divK RNG PV (2 * ws) ltac:(lia) ltac:(lia) H).
Qed.
Lemma FRhd : rng RNG (HD / 2 ^ 3 + 2147450880) ((HD + 2 * hs - 1) / 2 ^ 3 - HD / 2 ^ 3 + 1).
Proof.
  pose proof (dkf_open _ _ _ _ _ _ _ HF) as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & H & _).
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & HHD & _).
  pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  exact (wsr_divK RNG HD (2 * hs) ltac:(lia) ltac:(lia) H).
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
Local Ltac acc_by H :=
  eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | first [lia | rewrite ?Z.mod_small by lia; lia]].
Local Ltac acc_div H := eapply (rng_acc_litZ _ _ _ _ _ _ H); [reflexivity | lia | div_lia0].
(* an access by its address: a shadow byte of the pending buffer, the window, prev, head, the z_stream, the state or a
   table of the image; else the frame, the pending buffer, the window, prev, head, the z_stream, the state, the image *)
Local Ltac symexF_acc_hook0 ::=
  lazymatch goal with
  | |- acc_in _ (zw (?X / 2 ^ 3 + _), _) =>
      lazymatch X with
      | context [p_pending_buf p] => acc_div FRpd
      | context [p_window p] => acc_div FRwd
      | context [p_prev p] => acc_div FRvd
      | context [p_head p] => acc_div FRhd
      | context [p_strm p] => acc_div FRzd
      | context [S] => acc_div FRsd
      | _ => acc_div HIS
      end
  | |- acc_in _ (zw ?E, _) =>
      lazymatch E with
      | context [sp] => acc_by FRf
      | context [p_pending_buf p] => acc_by FRp
      | context [p_window p] => acc_by FRw
      | context [p_prev p] => acc_by FRv
      | context [p_head p] => acc_by FRh
      | context [p_strm p] => acc_by FRz
      | context [S] => acc_by FRs
      | _ => acc_by FRi
      end
  end.

(** * AF across a store into the walk's own frame [sp - FR, sp) *)
Lemma AF_wbytes_topS : forall (m : word -> option byte) (b : Z) bs,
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

(* a separation goal (a shadow byte against a stored range): sh_apartS over the folded amem_rng facts of the two
   regions, chosen by the base each address contains *)
Local Ltac sh_close :=
  lazymatch goal with
  | |- ?a / 2 ^ 3 + 2147450881 <= ?lo \/ ?hi <= ?a / 2 ^ 3 + 2147450880 =>
      (* two nested matches: one match goal never binds two patterns to the same hypothesis, and both addresses are
         often in the same region *)
      match goal with
      | H1 : amem_rng ?L _ |- _ =>
          match a with context [L] =>
          match goal with
          | H2 : amem_rng ?L2 _ |- _ =>
              match lo with context [L2] =>
                eapply (sh_apartS a lo hi _ _ _ _ H1);
                  [unfold ds6_SIZE, zsl_SIZE; lia | exact H2 | unfold ds6_SIZE, zsl_SIZE; lia
                  | unfold ds6_SIZE, zsl_SIZE; lia]
              end
          end end
      end
  end.

Local Ltac side_closer :=
  try solve [ assumption
            | sh_close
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
            | symexF_acc
            | lazymatch goal with |- context [_ / _] => div_lia0 end ].

Definition dslVBA : bounds := [(32%nat, 2 ^ 63); (33%nat, 2 ^ 63); (34%nat, 6)].

Local Ltac run_genF pins fuel dirs rds vbx pvx F1 :=
  let R := fresh "R" in let HR := fresh "HR" in let Hfr := fresh "Hfr" in let Hms := fresh "Hms" in
  let pinsv := eval vm_compute in pins in
  let vb := eval vm_compute in (dslVBA ++ vbx) in
  let rdv := eval vm_compute in rds in
  let pv := constr:(S :: SP :: flush :: pvx) in
  lazymatch goal with |- context [mkst ?regs ?pc ?m s6a_rom] =>
    symexF s6a_segs dfsCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
  end;
  match goal with
  | _ : regs_ok _ _ _ |- _ => idtac
  | |- _ => side_closer
  end.
Local Ltac run_gen pins fuel dirs rds vbx pvx := run_genF pins fuel dirs rds vbx pvx F0.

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

Lemma cell_write_same_eqS : forall M a b (w : nat) v v',
  b = a -> v' = v -> 0 <= a -> a + Z.of_nat w <= 2 ^ 64 -> cell s6a_segs (wbytes M (zw b) (Z_to_le_bytes w v')) a w v.
Proof. intros M a b w v v' -> -> Ha Hw. apply cell_write_same; assumption. Qed.

(* a stored value against the frame fact's: arithmetic, the alignment of S, the flush values *)
Local Ltac val_eq :=
  first [ reflexivity | lia
        | rewrite land7_4S by lia; reflexivity
        | rewrite land7_kS by lia; reflexivity
        | rewrite mod8_offS by assumption; reflexivity
        | repeat (rewrite (szwrap_small 32) by lia); rewrite ?Z.mod_small by lia; lia
        | apply bv_eq; vm_compute; reflexivity ].

(* frame cells over a tower of frame stores: the offsets from the frame base decide apartness by computation *)
Lemma cell_wo_offS : forall M (B c1 c2 : Z) (w2 : nat) bs v,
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

Lemma cell_wo_off0S : forall M (B c2 : Z) (w2 : nat) bs v,
  cell s6a_segs M (B + c2) w2 v ->
  ((Z.of_nat (length bs) <=? 320) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 320)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 320 <= 2 ^ 64 ->
  cell s6a_segs (wbytes M (zw B) bs) (B + c2) w2 v.
Proof.
  intros M B c2 w2 bs v Hc Hb HB0 HB1. replace (zw B) with (zw (B + 0)) by (f_equal; lia).
  apply cell_wo_offS; [exact Hc | | exact HB0 | exact HB1]. rewrite Z.add_0_l. exact Hb.
Qed.

Local Ltac frame_cells :=
  repeat (first [ apply cell_write_same_at; [reflexivity | lia | cbn; lia]
                | apply cell_write_same_eqS; [reflexivity | val_eq | lia | cbn; lia]
                | apply cell_write_same_at; [lia | lia | cbn; lia]
                | apply cell_write_same_eqS; [lia | val_eq | lia | cbn; lia]
                | lazymatch goal with HB0 : 0 <= sp - 320, HB1 : sp - 320 + 320 <= 2 ^ 64 |- _ =>
                    first [ apply cell_wo_offS; [ | vm_compute; reflexivity | exact HB0 | exact HB1]
                          | apply cell_wo_off0S; [ | vm_compute; reflexivity | exact HB0 | exact HB1] ] end
                | apply cell_write_other;
                  [ | lia | cbn; lia | lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia
                  | rewrite ?length_Z_to_le_bytes; cbn [Z.of_nat Pos.of_succ_nat Pos.succ length Pos.add Pos.mul]; lia ] ]);
  try assumption.

Local Ltac clear_aparts := repeat match goal with H : _ \/ _ |- _ => clear H end.

Local Ltac apartF i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DFAST_FRAME6a in H.

Lemma wbytes_localS : forall bs (m m' : word -> option byte) (a x : word),
  m x = m' x -> wbytes m a bs x = wbytes m' a bs x.
Proof.
  induction bs as [|b bs IH]; intros m m' a x H; cbn [wbytes]; [exact H|].
  apply IH. cbv beta. destruct (bv_eqb x a); [reflexivity | exact H].
Qed.

(* DeflKit6a.DI_st_top for any base memory m1: a store into the walk's own frame, made on both memories *)
Lemma DI_st_topS : forall m1 m X (a : Z) bs,
  DI m1 m X -> sp - FR <= a -> a + Z.of_nat (length bs) <= sp -> DI (wbytes m1 (zw a) bs) (wbytes m (zw a) bs) X.
Proof.
  ltac2:(KReplay.run1z (kr_t_DFsA6a_22 ()) [] "#'`6p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004=S1=g004[S1>Q1:O1g005;S1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006LS1@g007gS1Af4f3f2O<g009?S1Bg009ZS1Cg00:[S1Dg00;oS1E!uR5<MS1F!s4$!s++!s//!s5+!s8%!u|&GO1!s$1S1H!s,%I!s@5JQ!tF4!s~'!sT6K!sT:!s/+H!sZ3!s^%Lg00=2S1M!vP:Q1@O6S1N!vu1g00>CS1Og00>`S1P!sV$O1!tR$!xY$QO2S1Rf4f3O;Q!vv$@?S1S!wiFQ1@Q1Af5f4g00APS1Tf3!xR$BjS1U!s2&DBS1V!s2&EZS1Wf3O1O?!t8%G2S1XQ!y;$GLS1Yf3O1Q1Y!tr&O3Q1BQ!sG'HfS1Z!sG%Z!sG-XQ1=Q1P!s?%!uT'O3O2O2O2g00JCS1[g00J_S1\!u,&AO2S1]f3O2Q!sB$K<S1^!u<$KYS1_g00L9S1`Q1:f3O2O1O2!s_$O2Q!zyH!v6%g00LYS1af8g00M[S1bf5O1f4O3Q1af7Q!s6,f6O<!|N%!s+%f0Q1CQ1DQ1JQ1KQ1LQ!xC3Q1Rf6f5!ww$Q!wrO8f7Q1Tf6O1Q1U!s,%V!s,%Wf6!w^&!vr'Y!s?%!wT6Q1Z!sB%!wO76!wO7!tvS9f8Q1Tf7!tv%!s,$V!s,%Wf7!tv47!tv>7!tv;7!tv5Q1[Q1]f7!s0&^f8Q1_Q!xw%7!xw\Q1af<Q1bf9O1f8!xm%;!s6-f:!xm5!vIN;f:Q1Tf9!vI%!s,$V!s,%Wf9!vI4:!vI>:!vI;:!vI<:!vI+;!vI,:!vI0g00N_!uEC5flushp,2ra!uR-p,2HHO<g00P6!sh%O1f4!v<P@f?Q1Tf>!v<%!s,$V!s,%Wf>!#47+QOS1cQ1Df@g00RRS1dp,1pO!#5}$!#4k$SZS1eg00T9S1f!s8$TXS1g!vA$Tf?O1!ua$UjS1h!s:/O7!w&$!t'+W<S1i!t'-2!#9i'jQ1e!s%$f!s6%kQ!t+&U!sp%Q!t#&U!t#9XBS1l!t#'jQ!se,V!se1V!se-g00YHS1m!sj'ZSS1n!sj%!vm&1SQ1W!sX$6!sV%[YS1o!sV$!sH$!sD'4!sD%\bS1p!sA23!sA%^>S1q!x#MAf@!sg'<g00_SS1r!sK$!vx&!u~&!uF&!sQ'5!#3u$!#3{&!}[QBQ1bf?O1f>!}[%A!s6-f@O<f0!w5&BQ!y63!w~'!w:'TfA!w:/!s5&!wy/CQ!xu,!wt/UfB!x[1B!s`6!xV:!s`0V!s`0m!s`&!xL7B!xL&Q!xG%C!x++B!xG&Q1p!s<2!#3?$!x=N!tK$!sb%<Q!x8-B!x8%!s,$!u$$!sL'!x82!us'D!vU<C!vU1C!vU3D!vU<!s`0V!s`0m!s`&!vU7C!vU1D!v?+C!vU-!s<1!vUTEfD!sb'!vU0C!vU%!s,$!u$$!sL'5!{e]FQ1bfCO1fB!{e%E!s6-fD!{e-F!wJ<E!wJ1E!wJ3G!wJ<F!wJ1F!wJ3G!wJ9F!wJ1G!w4+F!wJ-!s<1!wJTHfG!sb'!wJ0F!wJ%!s,$!u$$!sL'5!zw7H!uq<G!uq1G!uq3H!uq9G!uq1H!u[+G!uq-!s<1!uqTIfH!sb'!uq0G!uq%!s,$!u$$!sL'5!z;[JQ1bfGO1fF!z;%I!s6-fH!z;-J!vf<I!vf1I!vf3K!vf9J!vf1K!vP+J!vf-!s<1!vfTLfK!sb'!vf0J!vf%!s,$V!s,%!sL%5!yW0!u5$L!u59K!u51L!tw+K!u5-!s<1!u5TMfL!sb'!u50K!u5%!s,$V!s,%!sL%5!xsYNQ1bfKO1fJ!xs%M!s6-fL!xs%!v&$N!v&9M!v&1O!ul+N!v&-!s<1!v&TPfO!sb'!v&0N!v&%!s,$V!s,%!sL%5!x7-!te$P!tO+O!te-!s<1!teTQfP!sb'!te0O!te%!s,$V!s,%!sL%5!wgWRQ1bfOO1fN!wg%Q!s6-fP!wg%!uZ$R!uD+Q!uZ-S!s<+R!uZWTfS!sb'!uZ0R!uZ%!s,$V!s,%!sL%5!w?+pfT!tJ+S!tJWUfT!sb'!tJ0S!tJ%!s,$V!s,%!sL%5!v|UVQ1bfSO1fR!v|%U!s6-fT!v|%pfV!u?+U!u?WXfWQ1WfV!u?3V!u?%!s,$V!s,%!sL%5!va&!t2NYfXQ1WfW!t23W!t2%!s,$V!s,%!sL%5!vISZQ1bfWO1fV!vI%Y!s6-fX!vI%!u#N[fZQ1WfY!u#%Bg00`eS1sf[O1Q1B!sn%!s3&g00b<S1tg00cCS1u!tyBWfZO1O8f\f[O!#Lw%dUS1vf[Q!#\}'@O2S1wQ1@O3Q19g00eYS1xQ1XQ1;!u4%f0O1g00f2S1yQ!#eH$zO3O1S1{Q!sP'f]f1O1Q!s?%!#VH$i201xpB1120!#43&!wS,!uE$U!s,%V!s,%Wf[!wSW^Q1bf[O1fZ!wS%]!s6-f\!#X'&f0Q1sf]!vp/^!s3$Q1tQ!vfF]!vf$_f^!{Z&vf^Q!vT,Q!v$/`!v$4!u{1!tN'_!tNO^!tN$`f_!tN+_!tN;a!tN>!wI/!tN$U!s,%V!s,%Wf_!wIWbQ1bf_O1!v<%afa!s6-f`!wI,!uo&a!uoOa!uo$cfb!uo+b!uo;d!uo@!t?Kb!t?$dfc!t?+c!t?;e!t?<!w-/c!w-%!s,$V!s,%Wfc!w-WfQ1bfcO1!v'%afe!s6-fd!{Q/!u`Hd!u`$ffe!u`+f!u`;h!u`>!s`$g!s`;i!s`:!v@/g!v@%!s,$V!s,%Wfg!v@WjQ1bfgO1ff!v@%i!s6-fh!v@/vfi!u%;l!u%Fj!u%%!s,$V!s,%WfjO1O5f!sN0k!sN%!s,$V!s,%Wfk!uQ%!#d''!#ZT&l!#Jb$OQ1j!#dU,2S1|!wh&!sU/U!sU'!#d~7!#K]&!sJ&Z!sJ2g00fTS1}g00gbS1~Q1W!sQ$1Q!s2$!sT'1S20!s}0^!#e>&=g00i;S21!s`+O2O1S22g00jVS23!s>+S24O2!s`/Q!s[$!t1+O2S25O1S26Q!s\$!tJ-7O2S28!tO&[g00l3S29Q!sw%[Q26Q2!#RJ'!#E#VoQ1bflO1fk!yD%n!s6-fm!#=^$!wh1n!vm%!wV9o!wVFo!wV9Q1}!w@%!sG$1Q!w=<!v[%!sL%!w8%:!vU%!s9%S2;O2Q!vR,Q29Q!s9$!vM&:!vM1!u94p!u9Fp!u9Cp!u9Hp!u9,<!u9&!s9$S2=!u95=!u9,<!x^]sQ1bfpO1fo!x^%r!s6-fq!x^5Ufr!v-Fs!v-Cs!v-Hs!v-,>!v-&!{m&?!v-5?!v-,>!x?>Vft!tkCt!tkHt!tk,@!tk&!s9$S2A!tk5A!tk,@!wq[wQ1bftO1fs!wq%v!s6-fu!wq5Vfv!u`Cw!u`Hw!u`,B!u`&!s9$S2C!u`5C!u`,B!wK3!tE'x!tEHx!tE,D!tE&!s9$S2E!tE5E!tE,D!v}Y{Q1bfxO1fw!v}%z!s6-fy!v}+!u:'z!u:H{!u:,F!u:&!s9$S2G!u:5G!u:,F!z|4!t%4|!t%,H!t%&!s9$S2I!t%5I!t%,H!v;Vp+01@Q1bf|O1f{!v>%~!s6-f}!z=/!ty4~!ty'!tv&!s6&!ts33Q1W!t8$!sE&!u#%!#;j1!sF,!s&$2!sf6A!sfBA!sf,!u~VDQ1b!sl&!t[%3!s?&C!s?4p+01B!v8%!tp1C!tpBD!tp,g00lQ!trC!#}D?!v@$!vC$1@!sD$!tG$!s0$g00mlS2JQ1jQ1E!$6?0!$69'2KO1S2L!s2%MO1S2NO2S2OO2S2PO2S2Q!t0,29p,1S!uP%1^p,1S!$5r3!$7`4F!#|c,2RO1S2S!uv$!s$32Q2OO2O2S2T!t@%g00nIS2UQ29!#xO'O2S2V!tM%!#xc,|O2S2W!sf$S2XO2S2Y!u'/!#pN'O2S2Z!sd'i!sd0[!sd&\O2S2]!sd1l!sd,^!sd'!#j3'!#F:$!#7''2S2_O2S2`!sv&aO2S2b!sv/g00neS2c!s{'!sx&!s7'Q1RO2S2d!v++e!t[1n!t[,f!t['!s:&!wS32K!v},S2g!w$&S2hO2S2i!tb1102S2j!z4$!t'%k!tf'!s;'Q28O2S2l!sk&mO2S2n!sh/18S2o!sh-pQ2U!sh$!s;'!#:Y%20O2S2q!t]+rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!~m%2QQ2z!~8VI!}w&F!}w%E!~8+H!s?4p+01G!~8$!t;&BQ2TQ2y!tDVM!t'&J!t'%I!tD+L!s?4p+01K!tD%!t;%BQ2YQ2x!tDVQ!t'&N!t'%M!tD+P!s?4p+01O!tD%!t;%BQ2]Q2w!tDVU!t'&R!t'%Q!tD+T!s?4p+01S!tD%!t;%BQ2bQ2v!tDVY!t'&V!t'%U!tD+X!s?4p+01W!tD%!t;%BQ2eQ2u!tDV]!t'&Z!t'%Y!tD+\!s?4p+01[!tD%!t;%BQ2iQ2t!tDVa!t'&^!t'%]!tD+`!s?4p+01_!tD%!t;%BQ2nQ2s!tDVe!t'&b!t'%a!tD+d!s?4p+01c!tD%nQ2sg012=S2{!$AW3!$G;<!#9F4!#9C14O1S2|!#996S2}O6!uM1Q1R!tz&g!tz&e!tz%dO3S2~p+01f!$BuN2}!$J+62Q2RO1S30O1S3!t_/32!tL&h!tL533Q2~Q1T!tR%1Q1U!s0+V!s0+W!s0&O?S3!#r5$!#Bc$Y!sH+!$>[8!sE+!$>^5!sB+!$>a0S35O2g012X!#?vS2}Q32p,2HH!w0$!t/$!ud$!ub$p+01`g0142S36!#AB2f!vH$2S37O1S38!#;+&_Q37!s>%9Q!s[&:!v^%2S3:O1S3;!sQ-!s7$<O2S3=Q36Q25O1S3>!sG&26O2S3?g014WS3@Q1jQ2NO2S3AQ!#?B%jO2S3!#E>'NO2!s?&2OO2!#^M$S3C!s/'D!tF'!s\$Eg015?S3Fg015[S3G!t,%f1O3pB0000i212HapB0121S3HQ3EQ3F!t9'!t-+pB1!sF$If1g016?S3Jg016Yg017?!t<'O2Q3BeS3KO1S3LQ3C!x=$=g017`S3Mg018@S3NO1Q1>Q3NO1g018lS3O!sK%9JS3PQ1=f!xZ$Q!t8$9hS3RQ1=O1O4S3Sg01:FS3T!s8$g01:dS3Ug01;HS3V!s;'<3S3Wg01<RS3XQ3Xg01=2S3Yg01=RS3ZQ!sQ&Q3WQ!sG$Q!sB$>6S3[!tX%>aS3\!s1%?DS3]!u>$3O2S3^g01?gS3_Q1=Q3!tw$`O3S3ag01@JS3bQ!sT&!#E$%2S3cO4g01A1S3dO7Q1yQ3XO1Q!tU9Q!tP$Q!tK$Q3^Q!t6%2}O2S3eO3S3fQ3bQ3cO4Q3dO7S3gO8g01AQ!ss,YO2S3hg01B3f0f2Q!wo$BeS3ig01CES3jO2Q1XQ!s6%ef0f!w~$jO3dg01DQ!t?$9f1O3O4S3ki224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!yf$5i264__x2!s4$6!x|%Q1[Q1\f0!v\$f!#E5&\f1!u]$f2!z005!s+$6f0p+01l!~&$p!#7n$i277__arith!tH$7i286__sat5!s6$8i29!s6%4!s6$9!s<':5cstr1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$<!tg%!#3G&O2S3l!~@&eQ38Q39Q3;Q3=Q3>Q3?Q3AQ3DQ3HQ3IQ!{c-!x7$MQ!{\/Q!{W$Q3Qf1Q!{W%!yq$mO4Q!{@&Q3U!y49!yK>g01E0S3n!yP'cO3S3oQ!zP,F!zP+p!yU+q!zN,qO8Q3hQ3k!xX%!xL%!xC%!x;%!x3%i2=4__x3!s4$=!uZ,!$Ns$0f!t/$r!yj$!s9%1f2O2!uX%s!xH5!s+$=f0!#<J%_!#6G+kO2O1S3t!xh%+01`O!x8%7!x8%!xD/!x;%!x2%!x&%OCQ2{Q34Q35Q2{!$89$Q2~!$H6D!#8A&!$H9+!s8+!$?_,!sq$!$@B8!sg4!s8,O7S3u!sj1!$9q8!sj4V!sj0v!sj$m!sj'!$4h5!sU'6S3w!sS$o!sS%!sJ$!sF-4S3x!sF$p!sC63S3y!sC$q!#?_I32Q!#>r%!sj+<S3z!#q3,!s=&!#?1A5S3{O2S3|O2S3!}/$~O2S40O2S41O2g01ESS42!#>D]Q1fQ1kg01FjS43g01GUS44!s<%O2Q3Bg01GmS45g01HRS46Q1=Q44Q1_Q2Ug01I1S47Q1fQ29Q3JQ1=Q29O2S48!x4$j!s:&1jO2S49O<!#35G!#3+3!#;>$!~r,!#9$?_!tS,:g01ISS4;!s<&!tU%<!~S&!~C;Q3Bf0!|oN4Q43!v1$k!$Ve&!s%2kO1S4=O1S4>O1S4?O1S4@O1S4AO1S4BO1S4C!#@X$!#[D$2|O1S4DO2S4EQ45Q!w;1Q47!vz&49Q4CQ4D!w'&!sX%F!w'~!w'+4<Q!vs+!tE%G!vsC4E!vsQO@g01J:S4Hg01KAS4Ig01K!#7g$=O2S4JQ1fg01L=Q2}!{[%2sp!{`1O6S4Kg01MPS4L!s`%Q29Q29O4S4MO4S4NQ4IQ4JQ1kQ4KQ4MO4!|d$N0S4OQ1Dp!#J-$!#6%Fg!#6%3!s8$p!#H//UQ!#G}4g!#G}%4PO1S4Q!#GR+!s7%RO2S4S!#H$/fO2S4TO1S4U!sT-T!sl%V!|e~!uw'O2S4WQ3bQ4W!xeC1[!vT,!sc'!xwCS4X!xz/S4YQ4QQ4SQ4UQ!uV=p-0Q!#?I6PQ1=f!u%$Z!#?<Ag01O?S4[!#?XSQ4:!{v$^!v+&g01OcS4\!sX7f3O6S4]!#G#J4:Q3b!t$,S4^!#@+Bi2>4__p!#EO$>!v4&1B!#M?$f0!#EA+29!v5%_!#?s3>f0Q2X!{^+fMO3!wxA!wu/!wrC@!#iZ&7O1S4`O2S4aQ!#O:'4`!#O:+JQ1j!s7$S4b!#OE'4c!s/'d!#N`%!#O0$4`!#O0+!#O&%4e!#O&/!sk,!#O&%4fQ3LQ4cf4Q3KO1S4g!y],1!#Nn%PGS4hQ3Ng01PgS4ig01QSS4j!sD%R<S4k!sR$kO2S4lQ!s?$Q!s:&!$h?%2S4m!s9'!}q$nO3S4oO3S4pg01ReS4qO2!zw'O3S4r!#GG2!s+%mf2!}k'O4f!}w+O4S4s!#GWB!{<:!zb:5O6S4t!~pB!#H/%g01SQS4u!uo$<!#H2&4O2S4vO3S4wO3Q3bg01T4S4x!sL&11Q2M!uc%y!{A&O7S4z!{{,!#InTQ3cg01TWS4{Q4w!#4G&!#PuH!#JK&!u=&WQ3cO3O3S4|Q3bQ!u,,8O3S4}!}C+~O8!#JKH!#JC$!}I1!s%%Bf3!#JQ&!#n`$f!#yg$!#mj%5!#ws%f!$6:%f3O2S51O!s['!s=%!#6X$f!$sF$!{N0!#K+7!~C,V!#]++!#:l-21!#:l$!~_'PfqO6!~a%i2?!#P\$!~k%?!~q5i2@!sH%!sX%@!sN-!#3/OL!}D0!{{;!#PP&!|%/!|5:!|2Z!yPAe!#Pg,5O2S52!z8'!|j:4O6S53!zX/!{QW\Q1=Q52Q3`!|m$!#8p+!s}+4^!z[P>S54!zX-!#76$}f1!#W0$!#WA%2!#[0$55!#9:,2!z+B>S56f0Q2P!#W['mfUp+01bO!#WG$!#9LGS57!yFB4aQ4dQ4eQ!#7}&Q!#7v3!y[6Qf!#6c33!yT-!s2-!yV\!#6GC!yS$2|O2S58Q3bQ!#5i,!y;aoQ3bQ58!#5aP!s[$!#5:'!#57VS59!#5:6f!#5'&Q3s!#4l&!#4}$:!#4bKS5;!$'K%}!ye$O2S5<!#Y%4oO2O1p+020fXp+01d!#4l&!s+$?!z/:!#4X;S5=!z;B1=!s%34hQ3NQ4i!#>Q/4?O2S5>!s:1>O2S5?!s:'lQ4mO3S5@O3S5AO3S5BQ4qO2!sw3!sl3=O2S5CQ4nO3S5DO3Q!#?;15EO3!#6@8PQ1=f4O2S5Ff2!s5&5O2S5G!#6=$!sL%!{m%f3!s\06O2S5Hf6!|4/S5IO4S5J!#H;DU>S5K!{=V!#=C$!#g@$!|J%SO2S5LQ3eO3S5M!s-$!#G]05N!#>?P!#@V'GO2S5OO3S5PO3S5Q!|`$M!#@A+5R!#@AaQ4{Q5P!}Y4U!v6\pQ4vO3S5S!ty$L!ux+T!#9gfL!#9g+!#dj'5U!t$+!x=W!#BA$!su+!sSA!uL%!xF-V!#4Q$S5W!#4XPi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%!#i4,!s%'g01UbS5X!#4s$Q1\f5!#j5$5Y!#l%$0!#fr'!#CZ&4O2O2Q5Y!#CZ$Z!#CZ1!||$[!#CZ'4!s7%\f7O2S5]!#<j%8!#<j%^!sD%_Q!tO'f4!#D2-5O2O2f6!tP+6!sl%`!~@%a!#6e3!#6qBA!s+$B!s+$C!#hm'!#Dc'!#he%!#XY/m!#Dk06fmp+01`p+01aO:!#7/,!#[E<@i2D1A!s3$DQ2{Q3uQ41Q!#cpc4=!#`:&fQ4=!#Px'!$;x%!$:W$5bO2S5c!#__9fQ29Q48Q4=Q5b!#__%!sX%d!#__~!#__':!#__+!tE%e!|F+!#Yx95c!#cTW4=Q!#bt&5b!#`s$5f!v39!v&%5d!#bl%!#ba~!#ba+5eQ4;Q!#bVD5f!#bVRQ4HQ!#aO'4=!#aO+Q!#aJ-!#oZ<g!#oZ3!#a@5Q!#LlF!#e{c3bQ!#ieD1[!u;$j!#`#D!vH/S5g!#_|]!#_rC!#Gs;^Q!#^{/!#^ND!#Ej&h!#^I+!#L#$!#^I&!#^?6S5if0Q2\!xV+fI!#^Bm!#KqG!#Dn1!#\J%g01V<S5!s1'e!sT$jO2S5kQ4mO3Q4nO3!#D+5l!wA,!#[rDz!#@be4v!#K=P!#B_4!#Yx$5m!#KV/S5n!#Yjc!#YJ+f3!#Y?,51!#Y3MS5of0Q2Z!#Y64U!#Y6,!yS'Lfm!#KH`Q57Q!#KKd!#JR'!yV$Q5kQ5?O3Q5@!yI,5EO3S5p!yD+!#I>CQ!#G$hO!xN+q!suC!#FHD!#Eha!z1%!#Eh+!#E;+r!z:VA!#E'$!#D{:Q!#D<+f5O3Q5]Q!#Cb05[!#CV%!#CCbS5s!#CFCU!#CF,!z{'6fi!#CFT!s-$!#CA$vQ40!#CAe>!#CA,>!#CA+QO2S5t!#C4B>Q1Q!$#r&!sX$u!#C4~!#C46!tE%v!#@=Ct!#C4X>!#C4'1Q!#C4%w!#C49!v&$5u!#C4~!#C44v!#C4Iw!#C4`>!#C49!$2|<g!$2|3!#C45MQ!#@|HQ5hQ!#>x$a!tB+fE!#>x~!#>x5!#>&,!#[-/!#Z`%2Q3m!#j6g!#c^B!#X{$!#cSM!#8I,!#=|XQ!#='$^!$Lz+!xY/!#='&!w^'Hfi!#='~!#=';!#<L,!#o045Gf4!#o0;5I!wsE!#;79!#^?T52O3!#[1$!#^-,!#>%f2!#DG2!#<Ee!#:y,Z!#:y9V!#:y,!xq'6fe!#:y_wQ3~!#:ye@!#:y,@!#W</GO1S5xO2S5y!#;%B@Q5x!#W7&!sX$z!#W7~!#W77!tE${!#82Cy!#;%X@!#W7+x!#;%%|!#;%9!v&$5z!#;%~!#;%4{!#;%I|!#;%`@!$9`/WN!#;'+!$F=9g!$\w$!#:l+I!$Fq$!s\DO6e!#;;P!st,f=!#;;O2fe!#;?_!#V]l]!#5}I!$DU%gO2O3S5}!#;0;!yH@}!#vi1!#WoF!#Wl'f1!#h2'2gO2S5~!#v]&!$P=%!s=$!$4d2!$7G,f!wt,@!wt0!#;OT1!$tK/g01X_S60O2S61!tO$eQ57!#Yl$!zH$!s7$!$RH%!s7$Q3<O2S6!t|%e!#<@M!#R?'5A!#u|8?Q!#uc5O3S63!#A[B!#<}$F!#<}-S64O4S65f1Q!$VcF!#u3h3!vf$6!#u3$67!#u34!y{G67!#=Yi!tm%cQ3pO3S68!t&$6!#=g2!#sg\66!#sg+c!#>f3!#TzV}!sr1!sS@!uF%!vw+!#UL$!#@$TQ!#Ct/!#s,,3!#s,$69!s-&:!#s0&5~Q69!}r'5:f4!$0@'5!$`l$3O2!#Uj+3!~8$!sK'5\!$7^$!#UkL!#Aa&!#AW'!~e'6!#AC,7!~o-!#7_<!tb%6!#9W$!t^%62!%$H,O2eO>!sR$!#Ag$xQ3}!#AgeB!#Ag,B!#Ag/5O1S6;O2S6<!#AgBBQ6;!#Ag%!sX%=!#Ag~!#Ag6!tE%>!#>pB6<!#AgXB!#Ag'6;!#Ag$6?!#Ag9!v&$6=!#Ag~!#Ag36>!#AgH6?!#Ag`B!#Ag/YgQ1}Q20Q1}!$at%!$w]$i!$w]%!#Ad&O3!%-L-!$Tg6f0O2S6@!#V:$!s3%AO7i2E1!$rc$Eg01ZE!%>g'!#B3&1S6B!tK+!tH%!t7=6@Q6AO7!sv%p+01EQ20f[O6!se,h!se>2q!#X$%2!tm$CO7!#Xd+i!s^A6Cp!$x/'f0!$Vv5h!$Vv%6DO1S6EQ!$VH'6D!s>%F!$Vs/gO2S6GO1S6H!sQ-G!sQ%IQ!$Ta0Q6EQ6FQ6HQ6I!#EMDr!u@,f9!#ENO!t5A!#YcC!{e4S!#EMY53!#;cAo!|9$!#E754~!$C&N!$C#-f!~x$3r!#Dd2!$+z,2!$J-4!#9G0>f0Q2pQ2q!wH-<!$mt/!#DzT!xiH4Q!$DC2nfVp+01c!$DCN!xnYQ59Q5;f0Q!$>x520!$>x&1fYp+01e!#\Qa!tpA!#\H1!#FS9!$=-$!#\6,!$=%85Gf5!#Fj-J!$F2F!#\]Zo!#\G:5W!#[QZ!v+3!#BX-4!#BP%K!$6_'S6LQ1[Q3rQ6K!{f-3f4O2S6Mf5!#Ba'6!#Ba$4!#Ba0!|5-4O2O2S6N!sZ+^f5f6O2S6O!#ByR!#qf$!$wl6lO2O1S6Pp+01m!}$17p+0!#:c$bO8!z+-!#]Z=i2F2Zi!s4$FQ6B!#9H$o!#;T+!%43&f!#;T$eO3S6Q!t>$!#:h,4e!sg$!#C`$yQ3|!#C`eA!#C`,A!#C`-2KO1S6RO2S6S!#C`BAQ6R!#C`&!sX$T!#C`~!#C`7!tE$U!#@iCS!#C`XA!#C`+R!#C`%V!#C`9!v&$6T!#C`~!#C`4U!#C`IV!#C``A!#rL8!%KN+!#@f24R!v>$I!$/d$Za!%}T$1[A!#@b-Q29O4i2G1ipB012Gp!#^{/AQ!$meH!#@,+m!t_,!#@,Q!#rjd!s%%!#Xc2CQ4p!#Xc3!#nS=!#9='!#8n,!s20!#9U7!s+$6J!s[3!#9r/5Q3mO4!$Xk^!$^c87O6!#`WJ!s/%!$Nl$6O2!%1[,5O1O2O3S6WO3S6XQ!$YQm!$qM%!$Q4$LO2S6Y!t#&S6Z!#Z@h6YO3Q4{Q6!$vb&S6[!#De/!#q'a>!z#61Bf5!#;H%0Q6M!$hU'!#Ih$!&em$X!y,$MQ6O!$6:$6N!$636!$-RH>f0Q2kQ27Q!%ux'!#x6%1Q!%_33!s>%!%b\$!}G+<f]faO9!}K-!#xU~!#xU-!}Q8!$Z'%@O2S6\Q5B!}\'!sM26\!#c]8!}zD!$Ym$7O2f8!}L-4!~%H!sh/8!sh2!s2/!#D~,8Q5H!~=I!#DvY!}L%!#z?M!|lE!|4-!$Uk$!#z9`i2H4__x!#Tq$Hi2I4__x8!s4$!y+=5XQ!#Eu$!|W$5`O2!#E|,29!$TM$!%k&%f3!&iM$^f8f9O2!|c&O!&ib&5^!$8K$!#F8&5!#F8-6O2O2!&j4,7!xG$5!#F2;!$8~O!s+$H!s+$If0!}[21mO1O1!#bf1!%iu3m!}h66fYf]p!#c/+=!}r-!#Fp=Q1pQ!#FA43!#FA-zQ3{Q2{Q1sQ2~O!&:l+!s4$S6!%fi$!&2\>!%<h$!%<,+8!%<t$O3S6^!sc$vQ2~Q3lQ2}O3S6_!&0'1!#\x9f1O4!&0@5S6`O2S6aO2S6bO2g01\[g01]m!sb$Q2~fxg01_@p!#Ze&g!#@R'dg01`K!t2&!tS$BQ1[!t;$g01aTS6cQ18!#M<$d!#E>%dQ62!yD$nf1!#TRG!#5<=5C!$K\,!$K6,!#qs44o!#qs7e!#5?1!#qI$!#4T-m!#qn0f!s5/O!$wpw!$q2$!#n$I3cQ4;!#=B%58Q66O3S6g!#?Bh6gQ!$ww7!#?4WaQ!$ra7!v?;g!umM3fQ3eO3!uj+S6h!#p}e!{0$f!$TG$2Uf1Q5:!#TL$iQ1[Q6Mf1O2S6jQ1[Q55!#UB$k!$U%%69f4!s\%4Q6!s\&l!#pdN!#T^/m!#[O%1nQ!|\%8!&v6%!#T]$!~@$c!#pt/!#LmB2i2J2Hx!uk$J!s+$0!#O1G!#^k5lfTp+01a!$|0O6m!t=B!#^nU1n!vE'ofW!v1%!$vh`6nO8O5Q2{Q6]Q6bg01b>!#7l%4hQ4JQ!%Bg&p!%h|$!tY-d!#YX$oO4Q3MQ4JO1S6pO3S6qp!#6P%p+01Xftg01cXQ!s=&p!#6X3df!sB'O2Q6mQ6ng01f2!t?%6oQ6p!s1+!%WcI!$-]>!|}@^!#~g1!|g?!v5$[f0f0O2!{J%!%[3%O1!wX-!#QiB!%Z,L!#j[>!#aqD3o!uKH!#34$!~z'[Q3rQ3r!uV'!}z%f0!#?g&O2!u_MO7O9!#VD$g@S6r!ys6fQ3<O4Q6pO3f0O2g01hHQ2}!#^Y-!%JO3p,2HL!#<NB!#N62!#;T3!s+0!#So%4Q6f!#IT@!sO,4!#J10!#I3[!%4~W!$-r$1O2S6s!#<?Y6s!#Ts+30!#Ts&t!#9`'g01ia!sr7O5!#<ibt!#<ir6s!sr3!w3:6h!#XZ:6O6!$-HZ!s+$!#U?35XQ6ig01jES6uO2Q6jQ6k!s<$lf7!#TxS>f0Q5X!#EY%,1Sf7!#<s$7!&2V%g01jbS6vO!#t<$!sQ'!$xn+!sV+2W!sH2i!sH4[!sH2l!sH4`!sH1!&0:&!sH-d!sj2n!sH361!sj2!#L&'!sk,l!sI$6uO2!s$/Q!#lN%f7!#>i$6p!#lHQQ!#493!#K5%4!#4P2,1SQ6v!s>4!&5A/!sC5i!sC?!$Xs&2_!sC5!&3z-!s`5!&3\&60!s`6!&2t-!#6N$!s$1f1O2eQ6rg01kf!%Z'>!sO$O:!#Aw-O8Q2{Q6^Q6aQ19Q1xQ6r!#OGIgO1O8Q6dO2O1g01m!$[9+ip+01j!#O++f1frf1f0O2O6!#CD/6^e!tM$_Q6`g01n!s~%!wx%!%~D1flO6!#P=$g01ob!t:,!t50m!t5&5!uZ04!#Yy&zefj!s4'!s:'4ep+01[!s3$!&'vN33!#AG%fO<ei2K3HIN!t>$Ki2L4HOUT!s4$L!t`%n20010!s#$12!s/&i2M1H!sK$Mi2N5Hstrm!s5$N!sZ+1!sZ3!sU'O3HP!#YW$O!sSEP3HHD!s3$P!sSEQ3HPV!s3$Q!sSER2HW!s2$R!sRES2HS!s2$S!sRET3Hsp!s3$T!sS?2!sS$U3Hol!sS$Ui2V3Hao!s3$V!w@=!t5'W4Eout!s4$W!sTEX3Ein!s3$X!u8EY2Lh!s2$Y!sREZ2L!uc%Z!sRE[2Lw!s2$[!v7E\2HC!sR$\i2]3HGR!s3$]i2^2MF!s2$^!t?E_3HAG!s3$_!sSE`3HR!z$%`!sSEa3HR!tn%a!sSC!wcEb2Z!xe%b!sRC!s+$F!sxEc2Zs!s2$c!sREd2C!x\%d!umEe2C!x\%e!sREf2C!x\%f!x\Eg3HRL!s3$gi2h3Ha!%b`$hi2i3Ha!sy%ii2j3HS!%{z$ji2k2H!y'%k!uZEl2H!#3x$l!sR'1!sR<m2b!vZ%!#5#$Ei2n1X!s1$ni2o1!s<%oi2p2m!tt%po").
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DFAST_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DFAST_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 320, sp) (the
   composition carries the base's agreement with the entry memory,        's SRA) *)
Local Ltac frame_agree :=
  repeat (apply agree_out_wbytes;
          [ | lia | rewrite ?length_Z_to_le_bytes; cbn; lia
          | let x := fresh "x" in let Hx := fresh "Hx" in
            intros x Hx; cbn [in_franges]; rewrite ?length_Z_to_le_bytes in Hx; cbn in Hx; lia ]);
  apply agree_out_refl.

(* the facts a block's reads need, from DI / AF / the spill slots (SPLL, destructed in its order) *)
Local Ltac open_m HDI HAF HSPL :=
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DFAST_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L96 & L136 & L128 & L208 & L112 & L120 & L48 & L40 & L32 & L104 & L8 & L16 & L192 & L200
                      & L24 & L144 & L176 & L168 & L160 & L152 & L184 & L88 & L80 & L72
                      & L64 & L56);
  unfold cell in L96, L136, L128, L208, L112, L120, L48, L40, L32, L104, L8, L16, L192, L200, L24, L144, L176, L168, L160, L152, L184, L88, L80, L72, L64, L56;
  pose proof (ubt_S8 _ _ (UBT_d _ _ _ _ _ _ _ _ _ _ _ HH)) as US8;
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws; pose proof (wf_lbs _ HWF) as Wlbs;
  pose proof (DeflSlow6_1_free.wf_ao _ HWF) as Wao;
  let A01 := fresh "A01" in apartF 0%nat 1%nat A01.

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


Local Abbreviation FRMSL := (DFsA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DFsA6a_1.SPLL S flush sp).
Local Abbreviation HREGSL := (DFsA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DFsA6a_1.fp_towerL S p zp).
Local Abbreviation IREGSL := (DFsA6a_1.IREGSL S sp).
Local Abbreviation FRETL := (DFsA6a_1.FRETL S sp).
Local Abbreviation FREGSL := (DFsA6a_1.FREGSL S sp).
Local Abbreviation TREGSL := (DFsA6a_1.TREGSL S sp).
Local Abbreviation CREGSL := (DFsA6a_1.CREGSL S sp).
Local Abbreviation MREGSL := (DFsA6a_1.MREGSL S sp).
Local Ltac the_DI := match goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => exact H end.
Local Ltac the_AF := match goal with H : AF6a _ _ _ _ _ _ _ _ |- _ => exact H end.

                      
(* a separation goal between two of the kit's regions (an array entry against a state store): one apart fact, posed
   only inside this goal (an apart disjunction in the run's context would slow every failed lia) *)
Local Ltac region_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      change (2 ^ 1) with 2 in *;
      first [ let A := fresh "Ap" in apartF 1%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 2%nat A; lia
            | let A := fresh "Ap" in apartF 3%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 3%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 4%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 2%nat 5%nat A; lia
            | let A := fresh "Ap" in apartF 1%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 0%nat 6%nat A; lia
            | let A := fresh "Ap" in apartF 5%nat 6%nat A; lia
            | change (2 ^ 2) with 4 in *; lia ]
  end.

(* a branch condition over 32-bit values read back as 64-bit (subw / addw / lw, then an unsigned compare) *)
Local Ltac bcond_close :=
  rewrite ?szwrap32_small by lia;
  repeat first [ rewrite (Z.mod_small _ (2 ^ 64)) by lia | rewrite mod64_negS by lia ];
  lia.

(* the frame facts as cells, for frame_cells across a run's frame stores *)
Local Ltac keep_frame HFRM HSPL :=
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DFsA6a_1.FRMSL in F;
  destruct F as (F312 & F304 & F296 & F288 & F280 & F272 & F264 & F256 & F248 & F240 & F232 & F224 & F216);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DFsA6a_1.SPLL in K;
  destruct K as (K96 & K136 & K128 & K208 & K112 & K120 & K40 & K32 & K24 & K104 & K0 & K8 & K192 & K200
                 & K16 & K144 & K176 & K168 & K160 & K152 & K184 & K88 & K80 & K72 & K64 & K56 & K48).

(* D6U/DeflSlow6u_2's value normalisation, DI forwarding over a run's stores (the keys name each store, last one
   first in the run's order: the list is reversed), and the state equation's closer, on DeflKit6a; here KFrame is a
   store into this walk's own frame (DI_st_topS, both memories) *)
Ltac mod_norm :=
  rewrite ?wrap8_mod', ?wrap16_mod', ?wrap32_mod; unfold pb, wb;
  rewrite ?Z.shiftr_div_pow2 by lia;
  change (2 ^ 32) with 4294967296; change (2 ^ 16) with 65536; change (2 ^ 8) with 256; change (2 ^ 7) with 128;
  repeat first [ rewrite mm16_8 | rewrite mm32_16 | rewrite mm32_8 | rewrite mm16_16 | rewrite mm8_8 | rewrite addm16
               | rewrite addm8 | rewrite sxaddm16 | rewrite sxaddm8 ].
Ltac mod_leaf := first [ reflexivity | lia | progress f_equal; mod_leaf ].
Local Ltac mod_side := first [ assumption | symmetry; assumption | mod_norm; mod_leaf ].
Local Ltac di_fwd_rec HDI M ks :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      lazymatch ks with
      | ?k :: ?rest =>
          di_fwd_rec HDI M1 rest;
          lazymatch goal with
          | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?m1 M1 ?X |- _ =>
              let H2 := fresh "HDI" in
              lazymatch k with
              | KInsH => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_ins_h ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KBlockStart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_block_start ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KStrstart => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_strstart ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KLookahead => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_lookahead ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KInsert => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_insert ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KSymNext => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_sym_next ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevLength => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_length ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPrevMatch => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_prev_match ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KMatchAvailable => lazymatch bs with Z_to_le_bytes _ ?v => pose proof (DI_st_match_available ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X v a H1 ltac:(lia)) as H2 end
              | KPb ?i ?c' => lazymatch bs with Z_to_le_bytes _ ?c =>
                  pose proof (DI_st_pb ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i c c' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              (* qualified: E1.BuildTreeLib (imported) has its own KFc *)
              | DeflSlow6_1_free.KFc ?t ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_fc ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a t i v v' H1 ltac:(cbn [toff]; lia) ltac:(cbn [tsize]; lia) ltac:(mod_side)) as H2 end
              | KPrev ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_prev ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KHead ?i ?v' => lazymatch bs with Z_to_le_bytes _ ?v =>
                  pose proof (DI_st_head ROM mem S p zp ds _ _ sp _ _ HH m1 M1 X a i v v' H1 ltac:(lia) ltac:(lia) ltac:(mod_side)) as H2 end
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DFAST_FR6a; lia)
                            ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              end;
              clear H1
          end
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H
  end.
Local Ltac di_fwd HDI M ks :=
  let ksr := eval cbv beta iota zeta delta [List.rev List.app] in (List.rev ks) in di_fwd_rec HDI M ksr.
Ltac st_leaf extra := first [ reflexivity | lia | progress extra; st_leaf extra | rewrite (szwrap_small 32) by lia; st_leaf extra | progress f_equal; st_leaf extra ].
Ltac st_peel extra :=
  lazymatch goal with
  | |- @eq deflate_state ?a ?a => reflexivity
  | |- @eq deflate_state (?f _ _) (?f _ _) => apply (f_equal2 f); [st_peel extra | st_leaf extra]
  end.
Ltac st_close extra := cbn [set_tree_fc tree_fc]; dsred; st_peel extra.
Local Ltac eq_DI := lazymatch goal with H : DeflKit6a.DI _ _ _ _ _ _ _ _ _ _ _ _ |- _ => eapply DI_eqst; [exact H|] end.

(* AF across a run's stores: into this walk's frame, or inside GDo (the state, the arrays, the pending buffer) *)
Local Ltac gdo_sub := unfold GDo; repeat first [ apply sub_franges_here; cbn; unfold ds6_SIZE, zsl_SIZE in *; lia
                                              | apply sub_franges_later ].
Local Ltac af_fwd_rec HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      af_fwd_rec HAF M1;
      lazymatch goal with H1 : AF6a _ _ _ _ _ _ _ M1 |- _ =>
        let H2 := fresh "HAF" in
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DFAST_FR6a; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2
              | pose proof (AF_wbytes ROM mem S p zp ds flush ra sp K FR HA (ds_strm ds) M1 a bs H1 ltac:(lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)
                              ltac:(rewrite ?length_Z_to_le_bytes; gdo_sub) ltac:(lia)) as H2 ];
        clear H1
      end
  | _ => let H := fresh "HAF" in pose proof HAF as H
  end.

(* a run's end with frame stores: DI / AF across them, FRMSL / SPLL / the extra cells, the register facts *)
Local Ltac st_fin HDI HAF EXTRA REGS :=
  clear_aparts;
  let HB0 := fresh "HB0" in let HB1 := fresh "HB1" in
  assert (HB0 : 0 <= sp - 320) by lia; assert (HB1 : sp - 320 + 320 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DFsA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DFsA6a_1.SPLL; repeat split; frame_cells|];
      EXTRA; REGS HR Hfr
    end
  end.

(* the state and the pending buffer lie on one side of the image *)
Lemma img_SL : S + 5968 <= IMG6A_LO \/ IMG6A_HI <= S.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & HS & _).
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x ltac:(unfold ZRF; cbn [in_franges]; right; left; unfold ds6_SIZE; lia) Hi).
Qed.
Lemma img_PBL : PB + PBL <= IMG6A_LO \/ IMG6A_HI <= PB.
Proof.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH) as (_ & _ & _ & _ & _ & HPB & _).
  pose proof (wf_lbs _ HWF) as Wlbs.
  apply img_apartL; [| lia]. intros x Hx Hi.
  exact (zrh_img _ _ _ _ _ _ _ HL x
           ltac:(unfold ZRF; cbn [in_franges]; right; right; right; right; right; left; lia) Hi).
Qed.

(* a separation goal against the image or its shadow: the state's and the pending buffer's sides of the image, and
   their amem ranges against the shadow *)
Local Ltac img_sep :=
  lazymatch goal with
  | |- _ \/ _ =>
      pose proof img_SL as IS; pose proof img_PBL as IP;
      pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (_ & AS1 & _ & _ & _ & AS5 & _);
      unfold amem_rng, SHB, HIGHMEM_LO, IMG6A_LO, IMG6A_HI, ds6_SIZE in IS, IP, AS1, AS5;
      change (2 ^ 3) with 8 in *; change (2 ^ 2) with 4 in *; Z.div_mod_to_equations; lia
  end.

(* a read of one of the two .got slots *)
Local Ltac got_rd :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 8 = Some bs /\ bytes_le_to_Z bs = ?v =>
    match goal with H : cell sg m ?a0 8 _ |- _ =>
      replace (zw a) with (zw a0) by (f_equal; lia);
      eapply (cell_read_at sg m a0 8 _ v H); rewrite Z.mod_small by (cbn; lia); reflexivity
    end
  end.

(* a read of a code table's byte at index i, by its cells fact C (the hook's cells_range_auto has no table bound) *)
Local Ltac tab_rd C i :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 1 = Some bs /\ bytes_le_to_Z bs = ?v =>
    eapply (bytes_read_at sg m _ _ _ i a v C);
      [ lia | first [ pose proof (length_code_bound i); lia | pose proof (dist_code_bound i); lia ]
      | lia | first [ reflexivity | assumption | symmetry; assumption ] ]
  end.

(* a 2-byte tree count read (stride 4: the hook reads strides 1 and 2 only), by its cell fact CF *)
Local Ltac tr_rd CF :=
  lazymatch goal with |- exists bs, rdn ?sg ?m (zw ?a) 2 = Some bs /\ bytes_le_to_Z bs = ?v =>
    lazymatch type of CF with cell _ _ ?a0 _ _ =>
      replace (zw a) with (zw a0) by (f_equal; change (2 ^ 2) with 4 in *; lia);
      (* no cbn here: it would unfold a table inside the index *)
      eapply (cell_read_at sg m a0 2 _ v CF); rewrite Z.mod_small by (change (8 * Z.of_nat 2) with 16; lia);
      reflexivity
    end
  end.

(* a closer for a run's side goals only, never the main goal (the one with the run's regs_ok): a failing lia on the
   main goal searches the whole open_m context *)
Local Ltac side_only tac := lazymatch goal with _ : regs_ok _ _ _ |- _ => idtac | |- _ => tac end.

(** * The heap of lz_contract6aF r2, the model's flush_block safety, the callees (      's DFsA6a_32 Section) *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
Variable AHEAPa : ABase.alayout -> footprint -> OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate ->
                  list ABase.ablock -> (word -> option byte) -> Prop.
Variables (L : ABase.alayout) (st : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec.AsanCtrl.astate) (LB : list ABase.ablock)
          (CI : list (Z * Z)).
Hypothesis HFRAME : FrameHeapA.aheap_frame_a AHEAPa CI.
Hypothesis HATOP : RunConst.ATOP + 4096 + K <= sp.
Hypothesis HLIVE : DeflBlkApiF6a.lz_live LB S p zp ds.
Hypothesis TFBITS : tr_flush_bits_run6aF.
Hypothesis AMEMCPY : asan_memcpy_run6aFk.
Variable FBSAFE : deflate_state -> option Z -> Z -> Z -> Prop.
Hypothesis HFB : DFsA6a_31.FBDI ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB FBSAFE.

Local Abbreviation LINV := (DFsA6a_30.LINV ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB).
Local Abbreviation KEEP := DFsA6a_30.KEEP.
Local Abbreviation EXITS := (DFsA6a_32.EXITS ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB).
Local Abbreviation linv_step1 := (DFsA6a_30.linv_step1 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation FKEEP_all := (DFsA6a_30.FKEEP_all ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation KEEP_via := (DFsA6a_30.KEEP_via ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                  HFRAME HATOP HLIVE).
Local Abbreviation match_armF := (DFsA6a_21.match_armF ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation lit_armF := (DFsA6a_21.lit_armF ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                  HFRAME HATOP HLIVE).
Local Abbreviation EXITS_pre := (@DFsA6a_32.EXITS_pre _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                   LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation bf_exitF := (@DFsA6a_32.bf_exitF _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                  LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation flush_ok := (DeflSlow6_M_free.flush_ok6 FBSAFE).
Local Abbreviation fdisp_ok := (DeflFast6u_S.fdisp_ok FBSAFE ws).
Local Abbreviation fhash_ok := (DeflFast6u_S.fhash_ok FBSAFE ws).

(** * longest_match at deflate_fast's frame, in the DI form at an anchor (DSlA6a_29.LMDI's; a Section hypothesis
    here, discharged from LmatchApi6a.longest_match_run6aF by DeflCallLmF6a.call_lm6aF) *)
Definition LMDIF : Prop :=
  forall mem0 m1 m X regs0 regs (hh : Z),
    LINV mem0 m1 m X regs0 -> DeflSlow6_M_free.lm_ok6 X hh -> CREGSL regs -> getr regs 11 = zw hh ->
    exists R m' ms,
      mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f_longest_match) : word) m s6a_rom)
             (mkst R ((waddr! (AddrA.f_deflate_fast + 0x800)) : word) m' s6a_rom)
      /\ fst (longest_match X hh) = set_match_start X ms
      /\ LINV mem0 m1 m' (set_match_start X ms) regs0
      /\ getr R 10 = zw (snd (longest_match X hh))
      /\ (forall r : reg, reg_in r LmatchApi6a.LM_CLOB6a = false -> getr R r = getr regs r).
Hypothesis HLM : LMDIF.

(* field facts over variable states (rewrites: no kernel conversion runs through longest_match or a tally) *)
Lemma ml_setF : forall Y v, ds_match_length (set_match_length Y v) = v.
Proof. reflexivity. Qed.
Lemma strm_setmlF : forall Y v, ds_strm (set_match_length Y v) = ds_strm Y.
Proof. reflexivity. Qed.
Lemma ins_strF : forall Y str,
  ds_strm (DeflSlow6_2_free.ins_str Y str) = ds_strm Y /\ ds_strstart (DeflSlow6_2_free.ins_str Y str) = ds_strstart Y.
Proof. intros Y str. unfold DeflSlow6_2_free.ins_str. cbv zeta. dsred. split; reflexivity. Qed.

(** * An arm's end (DFsA6a_21.endpcF bflush, HREGSL, a5 / a6) to the trip's exits *)
Lemma arm_exitF : forall mem0 m1 M Y regs0 R bf,
  LINV mem0 m1 M Y regs0 -> KEEP regs0 R -> getr regs0 4 = zw RTlsA.RATP_A ->
  HREGSL R -> getr R 18 = zw ((S + 96) / 2 ^ 3) -> getr R 19 = zw ((S + 172) / 2 ^ 3) ->
  (bf = true -> flush_ok Y 0) ->
  EXITS regs0 R (DFsA6a_21.endpcF bf) M (DeflSlow6_M_free.st_bflush Y bf).
Proof.
  intros mem0 m1 M Y regs0 R bf HLa HK HTP HRG P18 P19 HFO. destruct bf.
  - exact (bf_exitF mem0 m1 M Y regs0 R HLa HK HTP HRG P18 P19 (HFO eq_refl)).
  - unfold DeflSlow6_M_free.st_bflush. exists R, mem0, m1, M. cbn [fst snd].
    split; [exact HLa|]. split; [exact HK|]. split; [exact HRG | apply mstepsF_refl].
Qed.

(** * f + 0x324's test (match_length >= MIN_MATCH), then DFsA6a_21's arm: DeflFast6u_M.fdisp *)
Lemma dispF : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A ->
  IREGSL regs -> getr regs 10 = zw (ds_match_length X) -> fdisp_ok X ->
  EXITS regs0 regs (DFsA6a_6.mpcL (ds_match_length X)) m
    (DeflSlow6_M_free.st_bflush (fst (DeflFast6u_M.fdisp X)) (snd (DeflFast6u_M.fdisp X))).
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HTP HRG P10 (HSI & Hla & Hs262 & Hmo & Hfo).
  unfold DFsA6a_6.mpcL, DeflFast6u_M.fdisp in *. cbn [fst snd] in *.
  destruct (3 <=? ds_match_length X) eqn:E3.
  - apply Z.leb_le in E3. destruct (Hmo E3) as (Hmll & Hfd).
    destruct (match_armF mem0 m1 m X regs0 regs HL0 HK HRG P10 HSI Hs262 ltac:(lia) ltac:(lia) Hfd)
      as (R & M & Hms & HLa & HK' & HRG' & P18 & P19).
    apply (EXITS_pre regs0 regs R _ _ m M _ Hms).
    apply (arm_exitF mem0 m1 M (DeflFast6u_M.fmatch_st X) regs0 R _ HLa HK' HTP HRG' P18 P19).
    intros Hb. apply Hfo. apply Z.eqb_eq. exact Hb.
  - destruct (lit_armF mem0 m1 m X regs0 regs HL0 HK HRG HSI Hs262 Hla)
      as (R & M & Hms & HLa & HK' & HRG' & P18 & P19).
    apply (EXITS_pre regs0 regs R _ _ m M _ Hms).
    apply (arm_exitF mem0 m1 M (DeflFast6u_M.flit_st X) regs0 R _ HLa HK' HTP HRG' P18 P19).
    intros Hb. apply Hfo. apply Z.eqb_eq. exact Hb.
Qed.

(** * f + 0x2f4: the longest_match test, the call, its return (lmret_blk): DeflFast6u_M.st_lmf, then dispF *)
Lemma from_distF : forall mem0 m1 m X regs0 regs hh,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A ->
  IREGSL regs -> getr regs 11 = zw hh -> getr regs 13 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  0 <= hh < 65536 -> 0 <= ds_strstart X < 2 ^ 31 ->
  (DeflFast6u_M.fl_cond X hh = true -> DeflSlow6_M_free.lm_ok6 X hh) ->
  fdisp_ok (DeflFast6u_M.st_lmf X hh) ->
  EXITS regs0 regs ((waddr! (AddrA.f_deflate_fast + 0x2f0)) : word) m
    (DeflSlow6_M_free.st_bflush (fst (DeflFast6u_M.fdisp (DeflFast6u_M.st_lmf X hh)))
                                (snd (DeflFast6u_M.fdisp (DeflFast6u_M.st_lmf X hh)))).
Proof.
  intros mem0 m1 m X regs0 regs hh HL0 HK HTP HRG A11 A13 Hhh Hstr HLO HFD.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _).
  pose proof HDI as (_ & _ & (Ews & Ehs & Elbs)).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws.
  destruct (DFsA6a_5.dist_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs m1 m X hh HDI HAF HSPL HRG A11 A13
              Hhh Hstr ltac:(lia))
    as (R1 & Hms1 & GO & NGO & Hfr1).
  assert (HK1 : KEEP regs0 R1) by (apply (KEEP_via _ _ _ _ HK Hfr1); reflexivity).
  apply (EXITS_pre regs0 regs R1 _ _ m m _ Hms1).
  unfold DFsA6a_5.dist_pcL. unfold DeflFast6u_M.st_lmf in HFD |- *.
  change (DeflFast6u_M.fl_cond X hh) with (DFsA6a_5.dist_goL X hh) in HLO, HFD |- *.
  destruct (DFsA6a_5.dist_goL X hh) eqn:Eg.
  - (* the call *)
    destruct (GO eq_refl) as (CR1 & B11).
    pose proof (HLO eq_refl) as Hlmo.
    destruct (HLM mem0 m1 m X regs0 R1 hh HL0 Hlmo CR1 B11) as (R2 & m2 & ms & Hms2 & Ems & HL2 & C10 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity).
    pose proof HL2 as (_ & _ & _ & HDI2 & HAF2 & HSPL2 & _).
    assert (FT2 : FRETL R2).
    { pose proof CR1 as (_ & _ & FT1). unfold DFsA6a_1.FRETL in *. rewrite !Hfr2 by reflexivity. exact FT1. }
    assert (Hml0 : 0 <= snd (longest_match X hh) <= 258).
    { destruct Hlmo as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Lml). exact Lml. }
    destruct (DFsA6a_6.lmret_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF R2 m1 m2 (set_match_start X ms)
                (snd (longest_match X hh)) HDI2 HAF2 HSPL2 FT2 C10 Hml0)
      as (R3 & M3 & Hms3 & HDI3 & HAF3 & K3 & HRG3 & Hfr3).
    pose proof (linv_step1 mem0 m1 m2 _ regs0 M3 _ HL2 HDI3 HAF3 (FKEEP_all _ _ K3) ltac:(rewrite strm_setmlF; lia))
      as HL3.
    assert (HK3 : KEEP regs0 R3) by (apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity).
    rewrite <- Ems in HL3.
    apply (EXITS_pre regs0 R1 R2 _ _ m m2 _ Hms2).
    apply (EXITS_pre regs0 R2 R3 _ _ m2 M3 _ Hms3).
    replace (snd (longest_match X hh))
      with (ds_match_length (set_match_length (fst (longest_match X hh)) (snd (longest_match X hh))))
      by (apply ml_setF).
    apply (dispF mem0 m1 M3 _ regs0 R3 HL3 HK3 HTP HRG3
             ltac:(rewrite (Hfr3 10%bv eq_refl), C10, ml_setF; reflexivity) HFD).
  - (* no call: f + 0x324 *)
    pose proof (NGO eq_refl) as IR1.
    assert (Hml0 : 0 <= ds_match_length X <= 258) by (destruct HFD as ([] & _); assumption).
    destruct (DFsA6a_6.disp_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF R1 m1 m X HDI HAF HSPL IR1 Hml0)
      as (R2 & Hms2 & HRG2 & P10 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity).
    apply (EXITS_pre regs0 R1 R2 _ _ m m _ Hms2).
    exact (dispF mem0 m1 m X regs0 R2 HL0 HK2 HTP HRG2 P10 HFD).
Qed.

(** * f + 0x1d4: INSERT_STRING (lookahead >= MIN_MATCH): DeflSlow6_M_free.st_hash, then from_distF *)
Lemma st_hash_hiF : forall s1, 3 <= ds_lookahead s1 ->
  DeflSlow6_M_free.st_hash s1
  = (DeflSlow6_2_free.ins_str s1 (ds_strstart s1),
     arr_get (ds_head s1) (update_hash s1 (ds_ins_h s1) (arr_get (ds_window s1) (ds_strstart s1 + 2)))).
Proof.
  intros s1 Hl. unfold DeflSlow6_M_free.st_hash.
  replace (MIN_MATCH <=? ds_lookahead s1) with true by (symmetry; apply Z.leb_le; unfold MIN_MATCH; lia).
  apply DeflSlow6_2_free.ins_str_eq.
Qed.

Lemma st_hash_loF : forall s1, ds_lookahead s1 < 3 -> DeflSlow6_M_free.st_hash s1 = (s1, 0).
Proof.
  intros s1 Hl. unfold DeflSlow6_M_free.st_hash.
  replace (MIN_MATCH <=? ds_lookahead s1) with false by (symmetry; apply Z.leb_gt; unfold MIN_MATCH; lia).
  reflexivity.
Qed.

Lemma from_insF : forall mem0 m1 m s1 regs0 regs,
  LINV mem0 m1 m s1 regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A -> IREGSL regs ->
  3 <= ds_lookahead s1 -> fhash_ok s1 ->
  EXITS regs0 regs ((waddr! (AddrA.f_deflate_fast + 0x1d0)) : word) m (DeflFast6u_M.f_rest s1).
Proof.
  intros mem0 m1 m s1 regs0 regs HL0 HK HTP HRG Hl3 (HSI & Hla & Hs262 & HLO & HFD).
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _).
  pose proof HDI as (_ & _ & (Ews & Ehs & Elbs)).
  pose proof (DeflSlow6_1_free.wf_wsz _ HWF) as Wws. pose proof (DeflSlow6_1_free.wf_hsz _ HWF) as Whs.
  unfold DeflFast6u_M.f_rest. cbv zeta.
  rewrite (st_hash_hiF s1 Hl3) in HLO, HFD |- *. cbn [fst snd] in HLO, HFD |- *.
  destruct HSI as [Hs0 Hsl Hla0 Hih Hhm Hwm Hhs Hml Hms Hpl Hpm Hma Hstrat Hlazy Hsn Hse Hwb Hhb Hpb Hlh Hlfc Hdfc].
  pose proof (update_hash_range s1 (ds_ins_h s1) (arr_get (ds_window s1) (ds_strstart s1 + 2)) ltac:(lia)) as Hh.
  destruct (DFsA6a_4.ins_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs m1 m s1 HDI HAF HSPL HRG Hs0
              ltac:(lia) Hih ltac:(lia) ltac:(lia) Hhs ltac:(intros j Hj; apply Hwb; lia)
              ltac:(intros j Hj; apply Hhb; lia))
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & K1 & HRG1 & A11 & A13 & Hfr1).
  destruct (ins_strF s1 (ds_strstart s1)) as (Eo & Es).
  pose proof (linv_step1 mem0 m1 m s1 regs0 M1 _ HL0 HDI1 HAF1 (FKEEP_all _ _ K1) ltac:(rewrite Eo; lia)) as HL1.
  assert (HK1 : KEEP regs0 R1) by (apply (KEEP_via _ _ _ _ HK Hfr1); reflexivity).
  apply (EXITS_pre regs0 regs R1 _ _ m M1 _ Hms1).
  exact (from_distF mem0 m1 M1 _ regs0 R1 _ HL1 HK1 HTP HRG1 A11 A13 ltac:(apply Hhb; lia) ltac:(rewrite Es; lia)
           HLO HFD).
Qed.

(** * f + 0x324 straight after the fill (lookahead 1 .. 2: no insert, hash_head = NIL, no longest_match) *)
Lemma from_noinsF : forall mem0 m1 m s1 regs0 regs,
  LINV mem0 m1 m s1 regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A -> IREGSL regs ->
  ds_lookahead s1 < 3 -> fhash_ok s1 ->
  EXITS regs0 regs ((waddr! (AddrA.f_deflate_fast + 0x320)) : word) m (DeflFast6u_M.f_rest s1).
Proof.
  intros mem0 m1 m s1 regs0 regs HL0 HK HTP HRG Hl3 (HSI & Hla & Hs262 & HLO & HFD).
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _).
  unfold DeflFast6u_M.f_rest. cbv zeta.
  rewrite (st_hash_loF s1 Hl3) in HFD |- *. cbn [fst snd] in HFD |- *.
  change (DeflFast6u_M.st_lmf s1 0) with s1 in HFD |- *.
  assert (Hml0 : 0 <= ds_match_length s1 <= 258) by (destruct HSI; assumption).
  destruct (DFsA6a_6.disp_blkL ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs m1 m s1 HDI HAF HSPL HRG Hml0)
    as (R2 & Hms2 & HRG2 & P10 & Hfr2).
  assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK Hfr2); reflexivity).
  apply (EXITS_pre regs0 regs R2 _ _ m m _ Hms2).
  exact (dispF mem0 m1 m s1 regs0 R2 HL0 HK2 HTP HRG2 P10 HFD).
Qed.

End Walk.
End FXG.
