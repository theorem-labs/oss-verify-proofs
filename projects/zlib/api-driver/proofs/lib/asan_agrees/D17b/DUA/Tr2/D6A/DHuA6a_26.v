(*            (shared C5               , rules               ):                             ,                 11-15 text                      (unreplayed copy, md5                                 ):
   module paths, short qualifiers and NAME-ruled names only. Image values: see the RETARGET notes below (none yet =
   the 11-15 values). *)
(* reloc14 ae3a42f563497df569eb1bea646a880e *)
               
(*                   (ASan deflate side, footprint form;           item 2, huff's composition): deflate_huff on the
   dsl ASan image, the composition, part 6: the tail (tail_runH, DRlA6a_26.tail_runR's shape) from the tail's entry
   (f + 0x580, flush != Z_NO_FLUSH): insert := 0, then FLUSH_BLOCK(s, 1) on Z_FINISH or FLUSH_BLOCK(s, 0) when
   sym_next != 0 (fbt1H / fbt0H: _tr_flush_block through FBDI, block_start, _tr_flush_bits, the spill over SP + 176
   with the loop state's SPLL -> SPLLT, the inline flush_pending), to the epilogue with a0 = bs_code. Generated from
   dhu26.pre + dhu26site.part (x2) + dhu26tail.part by                           Kit: DHuA6a_1's. *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib Require RunConst Frame.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Spec Require AsanCtrl.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require ABase. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AFake_iface. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.AsanW Require AMalloc_iface.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.Sp Require ShadowKitA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2 Require RTlsA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D6S Require DeflBlkApi6_free DeflSlow6_M_free.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FrameHeapA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DeflBlkApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DStA6a_Y. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require TreesApiF6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require FlushPendF6a.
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
Ltac2 kr_t_DHuA6a_26 () := KReplay.lz_vm "#$'xI45stdpp9bitvector;definitions2bv00K47Corelib7Numbers7BinNums1N02!sD=8positive!sKI3I!sK+4Init9Datatypes6option00I:9OSSVerify6Proofs4zlib:api_driver3lib;asan_agrees8ZlibSpec6zmodel<DeflateState=d!s3%_state00I!u`=Z!sD/!tn24list00C<!tlT4D17b3DUA3Tr23D6A9DeflKit6a2DI!swg8DHuA6a_1<DHUF_FRAME6a!t$p9!t$&6a!v@25Logic3and00C9!t@T2E17BitsLib2BR!u%g6Segs6a8s6a_segs!{@>Z!zsI1!xcrFdC56Stdlib6ZArith6BinInt1Z3mulC!{gr>ds_lit_bufsize!uCrRZ!t~s9ds_window!t$s7ds_prev!s~whead!s~wstrm!}%82eq00!wBx_!y=$!t$r<ds_hash!t'%!{f;2l!sB=3sub!sC=ad!|d=6of_natC!#9r;lengthC8!uiT7CatExec6wbytes!#5WX:SymEx2Expr2zw!}Vq8dsh_roml!#8\hKBase6a;rom_local6a!ujY6MemRel5cell!vUZ8DSLayout8p!#36%K!xO;3nat!#8:-!sE71!{Xf6ZIface7arr_len!sxrget!vHb6p!#5V$!sldhead!slZZ!sl&;zsl_scalars!t_estrm!t_b9zsl_input!|:g<DeflBlkApi6a:zsl_outA!#Bth!~=,6RZmisc!s{q3CST!uyt5rod!#33a9!s7$_o!wgi!uf-GDo!tg`6mappedC!#G@7notK!#LcB2!#30l3arr!#=Rr8cs!|#&!t#r:cs_out_!#Bru<cs_avai!}-$!#Iz?!#IUq<region_facts!#@><pow!#A<=!#87b=p_pending_buf!#5oa6zp!}'$!sla5zp_inK!#PL;!wMr;BR_st_fram!#E%34Znat5Nat2Z9is_nonneg!wT<>pow_po!sN'!#H[74True00!sj<:pow!sf&K!#V`@1I4!sj&9micromega:ZM!s1';!t#%!v=$00K!sR56VarMap1t03!sD@2!sD@!tT7!sD,!tF75Tauto8GFormula08!sh6=Ring!uA+7!sQ'0C!su;5eKind!#Z2<uni!t\?4kind01!t|F4K!t|L!su77EnvRing5PExpr!st8!sI22!sIE1!tbD3Op203K!v=A1!v|<8B!uJ&C!z1@CZ!sT$Checker_soundK!#QH:1!ws=bool!#bG-!sF81!tZA=!tZ0C!zc<4find!w%E3!#N'qapart_ij!tg6;ZifyClasses;rew_iff_rev!#>s2Peano2lt!siB5mkrelI!#L@?0!#5N=6inj_lt!yyI5!#R6YFillWinMem5!v8$!ub,5Lists7ListDef3nth!yN=pro!#b:X3D6S@!#EZ,_free:zr_!#=8$sK!tAA1!#DB_Acells_write_other!#45E5!sJF3!#97A!#3`6!#97:2!xnD5Psatz06!sOK!tLO!#6HE5!sIE7!{&I!#8TF6!#_O8or!#9Z7!uv85!sOK7!#B,aA!#SE,!#@t%!swa8zsl_SIZE!#L578eq_ind_r!sD86!sD%!#_g<to_na!#J]s9!#J]$p!#Er[TreesRodBtrees_rod_clear_wr!#8hf:!t-'6a3R!#R[Z7RomRead<wr_ok_!#bG^!sq':!sq%reflC!#xi?;bv_unsigned!#Hmqrom!sL%!#Uka@!s7$_out!v9`!st&>!st,!v<$!th`sub_franges_here!st`:in!ss'!#Z:s7zrh_img!#5yE2!#5y75False!#=;[3DS68ds6!#4,$!#>#i3ZRFC>!zrg!#{I$263FXG4Walk=!z$%!#ix$S!xE`=!#\%$!zz'!#n@UStoreOk<!tb&grows".
Local Open Scope Z_scope.
#[local] Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache.
Local Ltac Z.euclidean_division_equations_cleanup ::= idtac.
Local Ltac lia_nd := first [ (repeat match goal with H : _ \/ _ |- _ => clear H end; lia) | lia ].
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
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6U Require DeflHuff6u_M.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_1.
Import DHuA6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_6. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_7. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_8. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_20. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_21. From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.DUA.Tr2.D6A Require DHuA6a_22.
(*                     , zlib 1.4: the wrap / pending preservation lemmas of the finish test (as DSlA6a_32) *)
From OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.D17b.D6P Require DeflSlow6_9p.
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
Local Abbreviation SP := (sp - 288).
Local Abbreviation K := DHUF_FRAME6a.
Local Abbreviation FR := DHUF_FR6a.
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
Lemma FRf : rng RNG (sp - 5008) 5008.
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
    symexF s6a_segs dhuCA fuel dirs rdv pinsv vb NoRegions pv NoVals F1 F0' RNG (mkst regs pc m s6a_rom) R HR Hfr Hms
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
  ((0 <=? c1) && (c1 + Z.of_nat (length bs) <=? 288) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 288)
    && ((c1 + Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? c1)))%bool = true ->
  0 <= B -> B + 288 <= 2 ^ 64 ->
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
  ((Z.of_nat (length bs) <=? 288) && (0 <=? c2) && (c2 + Z.of_nat w2 <=? 288)
    && ((Z.of_nat (length bs) <=? c2) || (c2 + Z.of_nat w2 <=? 0)))%bool = true ->
  0 <= B -> B + 288 <= 2 ^ 64 ->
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
                | lazymatch goal with HB0 : 0 <= sp - 288, HB1 : sp - 288 + 288 <= 2 ^ 64 |- _ =>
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
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, dsl_SIZE, zsl_SIZE, DHUF_FRAME6a in H.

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
  ltac2:(KReplay.run1z (kr_t_DHuA6a_26 ()) [] "#'Y=p%1p%2p%3p%4p%5p%6p'2g0000S10g000SS11g0011S12Q!s%1g001VS13O1O1S14O1S15O1S16!s7%7O1S18O1S19g002;Q10Q11Q15!sE%:O1S1;pB1!t:$<Q1<g002]g004=S1=g004[S1>Q1:O1g005;S1?p,3ROMp,3memp,1Sp,1pp,2zpp,2dsp,2spg006LS1@g007fS1Af4f3f2O<g009=S1Bg009XS1Cg00:YS1Dg00;mS1E!uR5<KS1F!s4$!s++!s//!s5+!s8%!u|&GO1!s$1S1H!s,%I!s@5JQ!tF4!s~'!sT6K!sT:!s/+H!sZ3!s^%Lg00=0S1M!vP:Q1@O6S1N!vu1g00>AS1Og00>^S1P!sV$O1!tR$!xY$QO2S1Rf4f3O;Q!vv$@=S1S!wiFQ1@Q1Af5f4g00ANS1Tf3!xR$BhS1U!s2&D@S1V!s2&EXS1Wf3O1O?!t8%G0S1XQ!y;$GJS1Yf3O1Q1Y!tr&O3Q1BQ!sG'HdS1Z!sG%Z!sG-XQ1=Q1P!s?%!uT'O3O2O2O2g00JAS1[g00J]S1\!u,&AO2S1]f3O2Q!sB$K:S1^!u<$KWS1_g00L7S1`Q1:f3O2O1O2!s_$O2Q!zyH!v6%g00LWS1af8g00MYS1bf5O1f4O3Q1af7Q!s6,f6O<!|N%!s+%f0Q1CQ1DQ1JQ1KQ1LQ!xC3Q1Rf6f5!ww$Q!wrO8f7Q1Tf6O1Q1U!s,%V!s,%Wf6!w^&!vr'Y!s?%!wT6Q1Z!sB%!wO76!wO7!tvS9f8Q1Tf7!tv%!s,$V!s,%Wf7!tv47!tv>7!tv;7!tv5Q1[Q1]f7!s0&^f8Q1_Q!xw%7!xw\Q1af<Q1bf9O1f8!xm%;!s6-f:!xm5!vIN;f:Q1Tf9!vI%!s,$V!s,%Wf9!vI4:!vI>:!vI;:!vI<:!vI+;!vI,:!vI0g00N]!uEC5flushp,2ra!uR-p,2HHO<g00P4!sh%O1f4!v<P@f?Q1Tf>!v<%!s,$V!s,%Wf>!#47+QMS1cQ1Df@g00RPS1dp,1pO!#5}$!#4k$SXS1eg00T7S1f!s8$TVS1g!vA$Tf?O1!ua$UhS1h!s:/O7!w&$!t'+W:S1i!t'-2!#9i'jQ1e!s%$f!s6%kQ!t+&U!sp%Q!t#&U!t#9X@S1l!t#'jQ!se,V!se1V!se-g00YFS1m!sj'ZQS1n!sj%!vm&1SQ1W!sX$6!sV%[WS1o!sV$!sH$!sD'4!sD%\`S1p!sA23!sA%^<S1q!x#MAf@!sg'<g00_QS1r!sK$!vx&!u~&!uF&!sQ'5!#3u$!#3{&!}[QBQ1bf?O1f>!}[%A!s6-f@O<f0!w5&BQ!y63!w~'!w:'TfA!w:/!s5&!wy/CQ!xu,!wt/UfB!x[1B!s`6!xV:!s`0V!s`0m!s`&!xL7B!xL&Q!xG%C!x++B!xG&Q1p!s<2!#3?$!x=N!tK$!sb%<Q!x8-B!x8%!s,$!u$$!sL'!x82!us'D!vU<C!vU1C!vU3D!vU<!s`0V!s`0m!s`&!vU7C!vU1D!v?+C!vU-!s<1!vUTEfD!sb'!vU0C!vU%!s,$!u$$!sL'5!{e]FQ1bfCO1fB!{e%E!s6-fD!{e-F!wJ<E!wJ1E!wJ3G!wJ<F!wJ1F!wJ3G!wJ9F!wJ1G!w4+F!wJ-!s<1!wJTHfG!sb'!wJ0F!wJ%!s,$!u$$!sL'5!zw7H!uq<G!uq1G!uq3H!uq9G!uq1H!u[+G!uq-!s<1!uqTIfH!sb'!uq0G!uq%!s,$!u$$!sL'5!z;[JQ1bfGO1fF!z;%I!s6-fH!z;-J!vf<I!vf1I!vf3K!vf9J!vf1K!vP+J!vf-!s<1!vfTLfK!sb'!vf0J!vf%!s,$V!s,%!sL%5!yW0!u5$L!u59K!u51L!tw+K!u5-!s<1!u5TMfL!sb'!u50K!u5%!s,$V!s,%!sL%5!xsYNQ1bfKO1fJ!xs%M!s6-fL!xs%!v&$N!v&9M!v&1O!ul+N!v&-!s<1!v&TPfO!sb'!v&0N!v&%!s,$V!s,%!sL%5!x7-!te$P!tO+O!te-!s<1!teTQfP!sb'!te0O!te%!s,$V!s,%!sL%5!wgWRQ1bfOO1fN!wg%Q!s6-fP!wg%!uZ$R!uD+Q!uZ-S!s<+R!uZWTfS!sb'!uZ0R!uZ%!s,$V!s,%!sL%5!w?+pfT!tJ+S!tJWUfT!sb'!tJ0S!tJ%!s,$V!s,%!sL%5!v|UVQ1bfSO1fR!v|%U!s6-fT!v|%pfV!u?+U!u?WXfWQ1WfV!u?3V!u?%!s,$V!s,%!sL%5!va&!t2NYfXQ1WfW!t23W!t2%!s,$V!s,%!sL%5!vISZQ1bfWO1fV!vI%Y!s6-fX!vI%!u#N[fZQ1WfY!u#%Bg00`cS1sf[O1Q1B!sn%!s3&g00b:S1tg00cAS1u!tyBWfZO1O8f\f[O!#Lw%dSS1vf[Q!#\}'@O2S1wQ1@O3Q19g00eWS1xQ1XQ1;!u4%f0O1g00f0S1yQ!#eH$zO3O1S1{Q!sP'f]f1O1Q!s?%!#VH$i201xpB1120!#43&!wS,!uE$U!s,%V!s,%Wf[!wSW^Q1bf[O1fZ!wS%]!s6-f\!#X'&f0Q1sf]!vp/^!s3$Q1tQ!vfF]!vf$_f^!{Z&vf^Q!vT,Q!v$/`!v$4!u{1!tN'_!tNO^!tN$`f_!tN+_!tN;a!tN>!wI/!tN$U!s,%V!s,%Wf_!wIWbQ1bf_O1!v<%afa!s6-f`!wI,!uo&a!uoOa!uo$cfb!uo+b!uo;d!uo@!t?Kb!t?$dfc!t?+c!t?;e!t?<!w-/c!w-%!s,$V!s,%Wfc!w-WfQ1bfcO1!v'%afe!s6-fd!{Q/!u`Hd!u`$ffe!u`+f!u`;h!u`>!s`$g!s`;i!s`:!v@/g!v@%!s,$V!s,%Wfg!v@WjQ1bfgO1ff!v@%i!s6-fh!v@/vfi!u%;l!u%Fj!u%%!s,$V!s,%WfjO1O5f!sN0k!sN%!s,$V!s,%Wfk!uQ%!#d''!#ZT&l!#Jb$OQ1j!#dU,2S1|!wh&!sU/U!sU'!#d~7!#K]&!sJ&Z!sJ2g00fRS1}g00g`S1~Q1W!sQ$1Q!s2$!sT'1S20!s}0^!#e>&=g00i9S21!s`+O2O1S22g00jTS23!s>+S24O2!s`/Q!s[$!t1+O2S25O1S26Q!s\$!tJ-7O2S28!tO&[g00l1S29Q!sw%[Q26Q2!#RJ'!#E#VoQ1bflO1fk!yD%n!s6-fm!#=^$!wh1n!vm%!wV9o!wVFo!wV9Q1}!w@%!sG$1Q!w=<!v[%!sL%!w8%:!vU%!s9%S2;O2Q!vR,Q29Q!s9$!vM&:!vM1!u94p!u9Fp!u9Cp!u9Hp!u9,<!u9&!s9$S2=!u95=!u9,<!x^]sQ1bfpO1fo!x^%r!s6-fq!x^5Ufr!v-Fs!v-Cs!v-Hs!v-,>!v-&!{m&?!v-5?!v-,>!x?>Vft!tkCt!tkHt!tk,@!tk&!s9$S2A!tk5A!tk,@!wq[wQ1bftO1fs!wq%v!s6-fu!wq5Vfv!u`Cw!u`Hw!u`,B!u`&!s9$S2C!u`5C!u`,B!wK3!tE'x!tEHx!tE,D!tE&!s9$S2E!tE5E!tE,D!v}Y{Q1bfxO1fw!v}%z!s6-fy!v}+!u:'z!u:H{!u:,F!u:&!s9$S2G!u:5G!u:,F!z|4!t%4|!t%,H!t%&!s9$S2I!t%5I!t%,H!v;Vp+01@Q1bf|O1f{!v>%~!s6-f}!z=/!ty4~!ty'!tv&!s6&!ts33Q1W!t8$!sE&!u#%!#;j1!sF,!s&$2!sf6A!sfBA!sf,!u~VDQ1b!sl&!t[%3!s?&C!s?4p+01B!v8%!tp1C!tpBD!tp,g00lO!trC!#}D?!v@$!vC$1@!sD$!tG$!s0$g00mjS2JQ1jQ1E!$6?0!$69'2KO1S2L!s2%MO1S2NO2S2OO2S2PO2S2Q!t0,29p,1S!uP%1^p,1S!$5r3!$7`4F!#|c,2RO1S2S!uv$!s$32Q2OO2O2S2T!t@%g00nGS2UQ29!#xO'O2S2V!tM%!#xc,|O2S2W!sf$S2XO2S2Y!u'/!#pN'O2S2Z!sd'i!sd0[!sd&\O2S2]!sd1l!sd,^!sd'!#j3'!#F:$!#7''2S2_O2S2`!sv&aO2S2b!sv/g00ncS2c!s{'!sx&!s7'Q1RO2S2d!v++e!t[1n!t[,f!t['!s:&!wS32K!v},S2g!w$&S2hO2S2i!tb1100S2j!z4$!t'%k!tf'!s;'Q28O2S2l!sk&mO2S2n!sh/16S2o!sh-pQ2U!sh$!s;'!#:Y%20O2S2q!t]+rO2S2sO2S2tO2S2uO2S2vO2S2wO2S2xO2S2yO2S2z!~m%2QQ2z!~8VI!}w&F!}w%E!~8+H!s?4p+01G!~8$!t;&BQ2TQ2y!tDVM!t'&J!t'%I!tD+L!s?4p+01K!tD%!t;%BQ2YQ2x!tDVQ!t'&N!t'%M!tD+P!s?4p+01O!tD%!t;%BQ2]Q2w!tDVU!t'&R!t'%Q!tD+T!s?4p+01S!tD%!t;%BQ2bQ2v!tDVY!t'&V!t'%U!tD+X!s?4p+01W!tD%!t;%BQ2eQ2u!tDV]!t'&Z!t'%Y!tD+\!s?4p+01[!tD%!t;%BQ2iQ2t!tDVa!t'&^!t'%]!tD+`!s?4p+01_!tD%!t;%BQ2nQ2s!tDVe!t'&b!t'%a!tD+d!s?4p+01c!tD%nQ2sg012;S2{!$AW3!$G;<!#9F7!#9C-4O1S2|!#996S2}O6!uM1Q1R!tz&g!tz&e!tz%dO3S2~p+01f!$BuN2}!$J+5!t\1S30!tA&h!tA531Q2~Q1T!tG%1Q1U!s0+V!s0+W!s0&O?S3!#DS-Y!sH+!$>P8!sE+!$>S5!sB+!$>V0S33O2g012V!#?kS2}Q30p,2HH!v}$!t/$!ud$!ub$p+01`g0140S34!#A72f!vH$2S35O1S36!#:y&_Q35!s>%7Q!s[&:!v^%2S38O1S39!sQ-!s7$:O2S3;Q34Q2!sr$<!sG&26O2S3=g014US3>Q1jQ2NO2S3?Q!#?7%jO2S3@!sU'NO2!s?&2OO2!$Ce-S3A!tC'!sY$Bg015=S3Cg015YS3D!t&%f1O3pB0000i212HapB0121S3EQ3BQ3C!t6'!t'/!sF$F!we$=g016=S3Gg016]S3HO1Q1>Q3HO1g017IS3I!sK%7gS3JQ1=f!x&$Kf1g018ES3LQ1=O1O4S3Mg018cS3N!s8$g019AS3Og019eS3P!s;':PS3Qg01:oS3RQ3Rg01;OS3Sg01;oS3TQ!sQ&Q3QQ!sG$Q!sB$<SS3U!tX%=>S3V!s1&aS3W!u>$3O2S3Xg01>DS3YQ1=Q30O2S3ZO3S3[g01>gS3\Q!sT&!#DE%2S3]O4g01?NS3^O7Q1yQ3RO1Q!tU9Q!tP$Q!tK$Q3XQ!t6%2}O2S3_O3S3`Q3\Q3]O4Q3^O7S3aO8g01?n!ss,SO2S3bg01@Pf0f2g01ABS3cg01A\S3dg01B<S3eO2Q1XQ!s6%\f0f2O2Q3eO!s7$CH!tD$9f1O3O4S3fi224__ffpB2122i238__varmap!s8$3i245__wit!s5$4i254__x1!y>$5i264__x2!s4$6!y%%Q1[Q1\f0!va$f!#DW&\f1!ub$f2!y`05!s+$6f0p+01k!}W$!}8$O3i277__arith!tH$7i286__sat4!s6$8i29!s6%5!s6$9i2:5cstr1!s5$:i2;!s5$0!s5$;i2<4cstr!s4$!||$!#vV&!wH%g!}g&eQ36Q37Q39Q3;Q3<Q3=Q3?Q3AQ3EQ!{\'!x0$GQ!{U/Q!{P$Q3Kf1Q!{P%!yj$hO4Q!{9&Q3O!y,9!yD>g01CgS3i!yI']O3S3jQ!zI,F!zI+k!yN+l!zG,lO8Q3bQ3!xL&!x@%!x7%!x/%!x#%i2=4__x3!s4$=!uZ,!$N1$0f!t/$m!y^$!s9%1f2O2!uX%n!x<5!s+$=f0!#;`%_!#5h+jO2O1S3o!x\%+01_O!x<%7!xB%!x8%!x/%!w~%!wv%OCQ2{Q32Q33Q2{!$7I$Q2~!$GFD!#7\&!$GI+!s8+!$>o,!sq$!$?R8!sg4!s8,O7S3p!sj1!$9%8!sj4V!sj0q!sj$m!sj'!$3x5!sU'6S3r!sS$o!sS%!sJ$!sF-4S3s!sF$p!sC63S3t!sC$q!#>oI30Q!#>5%!sj+<S3u!#pC,!s=&!#>LA5S3vO2S3wO2S3xO2S3yO2S3zO2S3{O2g01DJS3|!#=_]Q1fQ1kg01EaS3}g01FLS3~!s<%O2Q3@g01FdS40g01GIS41!|^$~Q1_Q2Ug01GhS42Q1fQ29Q3cQ1=Q29O2S43!x4$j!s:&1jO2S44O<!#3%A!~x4!#;'$!~f,!#8m?Y!tM,5g01HJS46!s<&!tO%7!~G&!~7;Q3@f0!|cH4Q3}!u}$k!$Ui&!s%2kO1S48O1S49O1S4:O1S4;O1S4<O1S4=O1S4>!#?g$!#ZH$2|O1S4?O2S4@Q40Q!w/1Q42!vn&44Q4>Q4?!vw&!sX%A!vw~1=Q47Q!vg+!t?%B!vgC4!vgLO@g01I1S4Cg01J8S4Dg01JT!w{$=O2S4EQ1fg01K4Q2}!{C%2sp!{H1O6S4Fg01LGS4G!s`%Q29Q29O4S4HO4S4IQ4DQ4EQ1kQ4FQ4HO4!|L$LgS4JQ1Dp!#I1$!#5iFg!#5i3!s8$p!#G2/UQ!#G$4g!#G$%4KO1S4L!#FU+!s7%MO2S4N!#G'/fO2S4OO1S4P!sT-O!sl%Q!|My!uq&O2S4RQ3\Q4R!xYC1[!vN,!sc'!xk=S4S!xn/S4TQ4LQ4NQ4PQ!uJ7p-0Q!#>q6JQ1=f!tu$U!#>dAg01N6S4V!#?$SQ45!{^$X!ux&g01NZS4W!sX7f3O6S4X!#FHJ45Q3\!t$,S4Y!#?TBi2>4__p!#Dk$>!v4&1B!#L0$f!#D],29!v5%Z!#?C3>f0Q2X!{L+fLO3!wl;!wi/!wfAQ!#N$$1EQ17O1S4[O2S4\Q!#M}'4[!#M}+JQ1j!s7$S4]!#N014^!#MK%!#Ms$4[!#Ms+!#Mm%4_!#Mm/!sh0!sF$`!v3'!#Ms%O>S4aQ3Hg01O^S4bg01PJS4c!sD%Q3S4d!sR$kO2S4eQ!s?$Q!s:&!$fa%2S4f!s9'!}C$gO3S4hO3S4ig01Q\S4jO2!z['O3S4k!#FS2!s+%hf2!}C'O4f!}O+O4S4l!#FcB!zx:!zF:5O6S4m!~HB!#G;%g01RHS4n!uo$7!#G>&4O2S4oO3S4pO3Q3\g01RkS4q!sL&11Q2M!uc%r!z}&O7S4s!{_,!#HzTQ3]g01SNS4tQ4p!#3w&!#OzH!#IW&!u=&RQ3]O3O3S4uQ3\Q!u,,8O3S4v!}#+wO8!#IWH!#IO$!},1!s%%Bf3!#I]&!#m&$f!#x1$!#l4%4!$6%$=f!$4\%f3O2S4yO!s['!s=%!#60$f!$qh$!{}3!#J84!~#,V!#[Y+!#:>/!$0K%!~C'NfoO6!~E5i2?!#Oh$!sB%?i2@!s6%!sL%@!~eS!v8,!{i;!#OJ&!{o/!{{:!{xZ!y>A_!#Oa,5O2S4z!y~'!|X:4O6S4{!zF/!{?WV!v2$zQ3Z!|[$!#8B+!s}+4Y!zIP>S4|!zF-!#qB$}f1!#Uv$!#V/%2!#Y{$4}!#8d,2!yrB>S4~f0Q2P!#VI'lf!yh$aO5!yW5!y75S50!#8yA4\Q4^Q4_Q!#7R0!yI6Kf!#6?33!yB-!s2-!yD\!#5{C!yA$2|O2S51Q3\Q!#5E,!y%ajQ3\Q51!#5=P!s[$!#4n'!#4kVS52!#4n6f!#4_&Q3n!#4H&f3O2S53!#4>KS54!$%I%}!yS$O2S55!#Wi4mO2!#j5$nfVp+01b!#4H6!s+$?!s+$!#445S56!y{B1=!s%34aQ3HQ4b!#=y/4:O2S57!s:19O2S58!s:'eQ4fO3S59O3S5:O3S5;Q4jO2!sw3!sl38O2S5<Q4gO3S5=O3Q!#>c15>O3!#5z8JQ1=f4O2S5?f2!s5&5O2S5@!#5w$!sL%!{a%f3!s\06O2S5Af6!|$/S5BO4S5C!#GGDT5S5D!{1V!#<k$!#em$!|>%SO2S5EQ3_O3S5F!s-$!#Fi05G!#=gP!#?~'GO2S5HO3S5IO3S5J!|T$F!#?i+5K!#?iaQ4tQ5I!}M4O!v6\kQ4oO3S5L!ty$E!ux+M!#9Ie5E!#9I+!#cF'5N!t$+!x=W!#Ai$!su+!sSA!uL%!xF-O!#4E$S5P!#4LPi2A4__x!s@%Ai2B4__x!sH%Bi2C4__x!sP%CQ!~:4g01TYS5Q!#4g$Q1\f5!#hc$5R!#jQ$0!#eN'!#C&&4O2O2Q5RO2O2S5S!#C&1!||$T!#C&'4!s7%Uf7O2S5!$3L$\f8!#<L$5W!sD%XQ!tO'f4!#CZ-5O2O2f6!tP+6!sl%Y!~@%Z!#6Y3!#6eBA!s+$B!s+$C!#gI'!#D3+!#6h,kO2O1S5[p+01l!#DM/m!#DM06fmp+01`!#=~$:!#759!#ZQ0@i2D1A!s3$DQ2{Q3pQ3{Q!#bdc48!#_:&fQ48!#PD'!$9|%!$8[$5\O2S5]!#^_9fQ29Q43Q48Q5\!#^_%!sX%^!#^_~!#V#'Y!t?,_!|R+!#Y+95]!#bHQ48Q!#ah&5\!#_m$5`!v#9!uv%5^!#a`%!#aU~!uh$_Q46Q!#aJD5`!#aJLQ4CQ!#`C'48!#`C+Q!#`>-!#n6<g!#n63!#`45Q!#X%B!#dca3\Q!#hAD1[!u5$j!#^s>!v</S5a!#^pW!#^fC!#GO;YQ!#]o/!#]BD!#EF&b!#]=+!#KI$!#]=&!#]36S5cf0Q2\!xD+fH!#]6g!#K;;!#DD1!#[H%g01U3S5d!s1&\!sT$jO2S5!#D=$Q4gO3!#CZ5f!w/,!#ZpDs!#@8e4o!#J_P!#B54!#Xv$5g!#Jx/S5h!#Xhc!#XH+f3!#X=,4y!#X1MS5if0Q2Z!#X44!~+$!#X4%!yA'Jfk!#JjTQ50Q!#Jmd!#It'!yJ$Q5eQ58O3Q59!y=,5>O3S5j!y8+!#H`CQ!#FJhH!xB+k!suC!#EjD!#E2a!y}%!#E2+!#D]+l!z-VA!#DM$!#DE:Q!#C^+f5O3Q5VQ!#C+05T!#Bx%!#BebS5m!#Bh4!#BV1U!#BV,!zo'6fi!#BVT!s-$!#BQ$qQ3z!#BQe9!#BQ,9!#BQ+QO2S5n!#BDB9Q1Q!#}v&!sX$o!#BD~!#BD0!t?%p!#?YCn!#BDR9!#BD'1Q!#BD%q!#BD9!uv$5o!#BD~!#BD-p!#BDIq!#BDZ9!#BD9!$0h<g!$0h3!#BD5MQ!#@@BQ5bQ!#><$a!t<+fD!#><~Q!#=F,!#Yx/!#YR%2Q3h!#hbg!#bDB!#Wm$!#b9M!#7q,!#=@XQ!#<G$^!$Ii+!xA0!#<G%!wL'Ffg!#<G~!#<G/!#;h,!#mP45@f4!#mP;5B!wgE!#:S9!#\}T4zO3!#Yo$!#\l,!#CWfz!#CW2!#;ae!#:=,Z!#:=9V!#:=,!xe'6fe!#:=_rQ3y!#:=e;!#:=,;!#Uh/GO1S5rO2S5s!#:EB;Q5r!#Uc&!sX$t!#Uc~!#Uc1!t?$u!#7ZCs!#:ER;!#Uc+r!#:E%v!#:E9!uv$5t!#:E~!#:E-u!#:EIv!#:EZ;!$7$/VE!#:G+!$CE9g!#n3$!#:0+I!$Cy$!s\DO6e!#:WJ!sn,f<!#:WI2fe!#:[S!#U'lX!#5MI!$AK%gO2O3S5w!#:L;!y&@w!#tk1!#V=F!#V:'f1!#f@'2gO2S5x!#t_&!$M#%!s=$!$2/2!$4a,f!wb,>!wb<!#:k<1!$p?/g01WVS5yO2S5z!tC$eQ5!$wu%!y|$!s7$6!s\%!s7$Q3:O2S5{!sS&!#;\L!#Pw'5:!#s~88Q!#se5O3S5|!#@kB!#<A$?!#<A-S5}O4S5~f1Q!$SAF!#s5h12Q2RO1S60O2S61!#s=$62!#s=4!ywG62!#<}i!tu%]Q3kO3S6!tW$6!#}E4!#qq[61!#qq+]!#>23!#SbVw!sr1!sS@6!vw1!#T4$!#?LTQ!#C@/!#q7,3!#q7$64!s-&5!#q:&5xQ64!}n'53f4!$-+'5!$]F$3O2!#TR+3!~4$!sK'5U!$58$!#TSL!#A,&!#@{'!~a'6!#@g,7!~k:!#FL1!tb$5z!~=&!s3${!$|D,O2eO>!sR$!#A3$sQ3x!#A3e=!#A3,=!#A3/5O1S66O2S67!#A3B=Q66!#A3%!sX%8!#A3~!#A30!t?%9!#>HB67!#A3R=!#A3'66!#A3$6:!#A39!uv$68!#A3~!#A3,69!#A3H6:!#A3Z=!#A3/X^Q1}Q20Q1}!$^H%!$sL$i!$sL%!#A0&O3!%&0-!$QS6f0O2S6;!#Tz$!s3%<O7i2E1!$nU$Eg01Y<!%:K'!#AW&1S6=!tK+!tH%!t7=6;Q6<O7!sv%p+01EQ20f[O6!se,h!se>2q!#Vh%2!tm$>O7!#WL+i!s^A6>p!$sv'f0!$Sb5h!$Sb%6?O1S6!$KB&1_Q6?!s>%A!$S_/gO2S6BO1S6C!sQ-B!sQ%DQ!$QY0Q6@Q6AQ6CQ6D!#Dq>r!u:,f8!#DrI!t%A!#XK7!{G4M!#DqZ{!#;3Aj!{s$!#D[54w!$@>N!$@;-f!~T$3m!#D02!$&T,2!$G04!#8o0>f0Q2pQ2q!w6-:!$j&;!#DF<!wBB|Q!$AE2mfUp+01b!$AEH!xJMQ52Q54f0Q!$;z6n!$;z&of!{P$c!#ZmU!tXA!#Zd2!#ES8!$:0$!#ZR,!$:'85@f5!#Ej,6E!$C$F!#ZyZj!#Zc:5P!#YmZ!v+4!#AP,!#AH&F!$3a'S6GQ1[Q3mQ6F!{6-3f4O2S6Hf5!#AY'6!#AY$4!#AY0!{]-4O2O2S6I!sZ+^f5f6O2S6J!#AqR!#oF$!$sJ6lO2O1S6K!{4$!|P17p+0!#9s$bO8!yx:!#[v1i2F2Zi!s4$FQ6=!#8X$o!#:d+!%/2&f!{#%eO3S6!&$u'!#7,$1O4e!sg$!#BX$tQ3w!#BXe<!#BX,<!#BX-2KO1S6MO2S6N!#BXB<Q6M!#BX&!sX$O!#BX~!#BX1!t?$P!#?mCN!#BXR<!#BX+M!#BX%Q!#BX9!uv$6O!#BX~!#BX-P!#BXIQ!#BXZ<!#p+8!%F&+!#?^24M!w]$D!$+x$YX!%x0$1Z8!#?Z-Q29O4i2G1ipB012Gp!#]?/AQ!$iUB!#>}+m!tY,!#>}K!#pJX!s%%!#W32<Q4i!#W33!#l?=!#8e'!#8>,!s20!#8}7!s+$6E!s[3!#9B/5Q3hO4!$U1^!$Zo87O6!#^sJ!s/%!#X1$6O2!%+a,5O1O2O3S6RO3S6SQ!$Uom!$m'%!$M^$LO2S6T!t#&S6U!#X`h6TO3Q4tQ6!$r4&S6V!#C]/!#noa>!z#61Bf5!#:p%0Q6H!$dO'!#HH$!&`1$X!y,$HQ6J!$36$6I!$3/6!$'ZH>f0Q2kQ27Q!%p<'!#un%!$GJ'!#JX,!%m;'!}5-:f[f_O9!}9:!#v5r!}E8!$VI%;O2S6WQ5;!}P'!sM26W!#ay8!}nD!$V3$7O2f8!}@-4!}uH!sh/8!sh2!s2/!#DB,8Q5A!~1I!#D:Y!}@%!#wwM!|`E!|$-!$R1$!#wq`i2H4__x!#SE$Hi2I4__x8!s4$IQ!y+;5QQ!#E9$!|K$5YO2!#E@,29!$Pk$!%e:%f3!&c]$^f8f9O2!|W&J!&cr&5W!$5G$!#ET&5!#ET-6O2O2!&dD,7!xG$5!#EN;!$5zO!s+$H!s+$If0!}O3mO1O1!#`z1!}\4m!}\66fYf]p!#aC+=!}f:!#F41Q1pQ!#E]43!#E]-uQ3vQ2{Q1sQ2~O!&4|+!s4$S6XQ1!&/NA!%7h$!%7,+8!%7t$O3S6!%bD$vQ2~Q3gQ2}O3S6Z!&&;1!#[L9f1O4!&&P5S6[O2S6\O2S6]O2g01[Rg01\d!sb$Q2~fxg01^7p!#Y9&!%BN$p+01dg01_B!t2&!tS$BQ1!wK$fg01`KS6^Q18!#LX$_!#Df%_Q5{!yD$nf1!#PhM!#?U5!$HF'!$Gx,!#p144h!#p166`!#591!#o_$!#4N-h!#p+/6a!s5/O!$sjw!$m>$!#l6I3]Q46!#=0%51Q61O3S6b!#?0h6bQ!$sq7!#>zW[Q!$nm7!v?;a!umM3`Q3_O3!uj+S6c!#o3e!{&$f!$Pw$2Uf1Q5!%W]$6dQ1[Q6Hf1O2S6eQ1[Q4}!#TX$f!$QY%64f4!s\%4Q65!s\%g!#nrNQ!#Sb&!|G%7!&p1%!#ns$!#Sd%!#nsGO2i2J2Hx!uV$J!s+$0!#N>A!#]H5kfSp+01`!$wgI6h!t1C!#]K=!up&!#^b$a!$r8U6iO8O5Q2{Q6XQ6]g01a5!#6v%4aQ4EQ!%=1&p!%b>$!#W~,d!#W~$jO4Q3GQ4EO1S6kO3S6l!#5Z&p+01Xftg01bOQ!s=&p!#5b3c]!sB'O2Q6hQ6ig01di!t?%6jQ6k!s1+!%QaC!$'q>!|/@X!#|#1!{q?!v/$[f0f0O2!zT%!%T}%O1!wF:!#F00!%SwF!#h?>!#`,D3j!u?H!~2%!}x'[Q3mQ3m!uJ'!|x%f0Q!%Qt%O2!uSGO7O9!#Tj$f7S6m!y[6fQ3:O4Q6kO3f0O2g01g?Q2}!#\g-!%DY3p,2HL!#;@B!#Lt2!#:L3!s+0!#RU%4Q6a!#HF@!sO+5}!#H{0!#G}[!%/pW!$+$&60!#p?$n!#;<Y6n!#S^+!sr%O3S6!$]m&O7g01hX!sr7O5!#;fbo!#;fr6n!sr3!w8:6c!#WE:6O6!$'SZ!s+$!#T&35QQ6dg01i<S6pO2Q6eQ6f!s<$gf7!#ScS>f0Q5!&'_$[p,1Sf7!#;p$7!&']%g01iYS6qO!#qw$!sQ'!$sq+!sV+2W!sH2i!sH4[!sH2l!sH4`!sH1!&%A&!sH-d!sj2n!sH35z!sj2!#Jy'!sk,l!sI$6pO2!s$/!#;3'7!#=u4!#j[GQ!#4>3!#J+%4!#4U2,1SQ6q!s>4!&-H/!sC5i!sC?!$T~&2_!sC5!&,%-!s`5!&+c&5y!s`6!&'{-!#6S$!s$1f1O2eQ6mg01j]!%T:>!sO$O:!#A1-O8Q2{Q6YQ6\Q19Q1xQ6m!#N>IgO1O8Q6_O2O1g01kip!#ey&!s0$j!#M{+f1frf1f0O2O6!#BV/6Ye!tM$ZQ6[g01mN!sW$!wx%!%wV1flO6!#O4$g01nY!t:,!t50m!t5&5!uZ04!#Xp&uefj!s4'!s:'2ep+01[!s3$!%|}N31!#A4%fO<ei2K3HIN!t>$Ki2L4HOUT!s4$L!t`%n20010!s#$12!s/&i2M1H!sK$Mi2N5Hstrm!s5$N!sZ+1!sZ3!sU'O3HP!#XN$O!sSEP3HHD!s3$P!sSEQ3HPV!s3$Q!sSER2HW!s2$R!sRES2HS!s2$S!sRET3Hsp!s3$T!sS?2!sS$U3Hol!sS$Ui2V3Hao!s3$V!w@=!t5'W4Eout!s4$W!sTEX3Ein!s3$X!u8EY2Lh!s2$Y!sREZ2L!uc%Z!sRE[2Lw!s2$[!v7E\2HC!sR$\i2]3HGR!s3$]i2^2MF!s2$^!t?E_3HAG!s3$_!sSE`3HR!z$%`!sSEa3HR!tn%a!sSC!wcEb2Z!xe%b!sRC!s+$F!sxEc2Zs!s2$c!sREd2C!x\%d!umEe2C!x\%e!sREf2C!x\%f!x\Eg3HRL!s3$gi2h3Ha!%]%$hi2i3Ha!sy%ii2j3HS!%uk$ji2k2H!y'%k!uZEl2H!#3x$l!sR'1!sR<m2b!vZ%!#5#$Ei2n1X!s1$ni2o1!s<%oi2p2m!tt%po").
Qed.

(* DI and AF across the stores of a run into the walk's own frame *)
Local Ltac dia_top HDI HAF M :=
  lazymatch M with
  | wbytes ?M1 (zw ?a) ?bs =>
      dia_top HDI HAF M1;
      lazymatch goal with
      | H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M1 ?X, H1' : AF6a _ _ _ _ _ _ _ M1 |- _ =>
          let H2 := fresh "HDI" in let H2' := fresh "HAF" in
          pose proof (DI_st_topS mb M1 X a bs H1 ltac:(unfold DHUF_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2;
          pose proof (AF_wbytes_topS M1 a bs H1' ltac:(unfold DHUF_FR6a; lia)
                        ltac:(rewrite ?length_Z_to_le_bytes; cbn; lia)) as H2';
          clear H1 H1'
      end
  | _ => let H := fresh "HDI" in pose proof HDI as H; let H' := fresh "HAF" in pose proof HAF as H'
  end.

(* the DI base after dia_top's frame stores agrees with the old one outside the frame [sp - 288, sp) (the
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
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA) as HHI; unfold HIGHMEM_LO, DHUF_FRAME6a in *;
  pose proof (regions_amem _ _ _ _ _ _ _ _ _ _ _ HA) as (A0 & A1 & _ & _ & _ & A5 & A6 & _);
  unfold amem_rng, SHB, ds6_SIZE, zsl_SIZE in *;
  let RTC := fresh "RTC" in let SSS := fresh "SSS" in let SST := fresh "SST" in let SPB := fresh "SPB" in
  pose proof HAF as (RTC & SSS & _ & _ & _ & SPB & SST & _); unfold ds6_SIZE, zsl_SIZE in SSS, SST;
  let G1 := fresh "G1" in let G2 := fresh "G2" in
  destruct (shbase_cells s6a_segs _ (proj1 RTC)) as (G1 & G2); unfold cell, A_SHGOT, A_SHVAR, SHB in G1, G2;
  pose proof HSPL as (L40 & L48 & L32 & L8 & L24 & L152 & L144 & L160 & L16 & L136 & L176 & L168 & L120 & L112
                      & L104 & L96 & L88 & L80 & L72 & L64 & L56);
  unfold cell in L40, L48, L32, L8, L24, L152, L144, L160, L16, L136, L176, L168, L120, L112, L104, L96, L88, L80, L72, L64, L56;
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


Local Abbreviation FRMSL := (DHuA6a_1.FRMSL sp).
Local Abbreviation SPLL := (DHuA6a_1.SPLL S flush sp).
Local Abbreviation SPLLT := (DHuA6a_1.SPLLT S flush sp).
Local Abbreviation HREGSL := (DHuA6a_1.HREGSL S sp).
Local Abbreviation fp_towerL := (DHuA6a_1.fp_towerL S p zp).
Local Abbreviation FRETH := (DHuA6a_1.FRETH S sp).
Local Abbreviation FREGSH := (DHuA6a_1.FREGSH S sp).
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
  let F := fresh "HFRMc" in pose proof HFRM as F; unfold DHuA6a_1.FRMSL in F;
  destruct F as (F280 & F272 & F264 & F256 & F248 & F240 & F232 & F224 & F216 & F208 & F200 & F192 & F184);
  let K := fresh "HSPLc" in pose proof HSPL as K; unfold DHuA6a_1.SPLL in K;
  destruct K as (K32 & K40 & K24 & K0 & K16 & K152 & K144 & K160 & K8 & K136 & K176 & K168 & K120 & K112
                 & K104 & K96 & K88 & K80 & K72 & K64 & K56 & K48).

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
              | KFrame => pose proof (DI_st_topS m1 M1 X a bs H1 ltac:(unfold DHUF_FR6a; lia)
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
        first [ pose proof (AF_wbytes_topS M1 a bs H1 ltac:(unfold DHUF_FR6a; lia)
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
  assert (HB0 : 0 <= sp - 288) by lia; assert (HB1 : sp - 288 + 288 <= 2 ^ 64) by lia;
  lazymatch goal with HR : regs_ok _ _ _, Hfr : forall r : reg, _, Hms : mstepsF _ _ _ (mkst ?R _ ?M _) |- _ =>
    dia_top HDI HAF M;
    lazymatch goal with H1 : DeflKit6a.DI _ _ _ _ _ _ _ _ _ ?mb M _ |- _ =>
      exists R, mb, M; split; [exact Hms|];
      split; [the_DI|]; split; [the_AF|]; split; [frame_agree|];
      split; [unfold DHuA6a_1.FRMSL; repeat split; frame_cells|];
      split; [unfold DHuA6a_1.SPLL; repeat split; frame_cells|];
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

(** * The heap of lz_contract6aF r2, the model's flush_block safety, the callees (DHuA6a_21 / _22's) *)
Context {rc : OSSVerify.Proofs.zlib.api_driver.lib.asan_agrees.Lib.RunConst.runConstT}.
(* Spec.AsanCtrl in full: DeflCallFwF6a's imports bring another AsanCtrl into scope (the trip's file on) *)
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
Hypothesis HFB : DHuA6a_21.FBDI ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB FBSAFE.

Local Abbreviation LINV := (DHuA6a_20.LINVg ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB (DHuA6a_1.SPLL S flush sp)).
Local Abbreviation LINVT := (DHuA6a_20.LINVg ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB
                               (DHuA6a_1.SPLLT S flush sp)).
Local Abbreviation FKEEP := (DHuA6a_20.FKEEP sp).
Local Abbreviation KEEP := DHuA6a_20.KEEP.
Local Abbreviation FTREGSH := (DHuA6a_5.FTREGSH S sp).
Local Abbreviation flush_ok := (DeflSlow6_M_free.flush_ok6 FBSAFE).
Local Abbreviation linv_step1 := (DHuA6a_20.linv_step1 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation linv_step := (DHuA6a_20.linv_step ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation linv_step1T := (DHuA6a_20.linv_step1T ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                     HFRAME HATOP HLIVE).
Local Abbreviation linv_stepT := (DHuA6a_20.linv_stepT ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation linv_step176 := (DHuA6a_20.linv_step176 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                      HFRAME HATOP HLIVE).
Local Abbreviation FKEEP_all := (DHuA6a_20.FKEEP_all ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                   HFRAME HATOP HLIVE).
Local Abbreviation SPLL_keep2 := (DHuA6a_20.SPLL_keep2 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                    HFRAME HATOP HLIVE).
Local Abbreviation SPLLT_keep2 := (DHuA6a_20.SPLLT_keep2 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                     HFRAME HATOP HLIVE).
Local Abbreviation KEEP_via := (DHuA6a_20.KEEP_via ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                  HFRAME HATOP HLIVE).
Local Abbreviation KEEP_34 := (DHuA6a_20.KEEP_34 ROM mem S p zp ds flush ra sp RNG HA HF AHEAPa L st LB CI
                                 HFRAME HATOP HLIVE).
Local Abbreviation loop_flushH := (@DHuA6a_22.loop_flushH _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                     LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation fbdi_atR := (@DHuA6a_22.fbdi_atR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                  LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Abbreviation fbo_fpR := (@DHuA6a_22.fbo_fpR _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE HFB).
Local Notation olenX X := (Z.of_nat (length (cs_out_rev (ds_strm X)))).

Local Ltac via1 H := lazymatch goal with |- getr _ ?r = _ => rewrite (H r eq_refl) end.
Local Abbreviation fp_copy_tailR := (@DHuA6a_21.fp_copy_tailL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                      LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE).
Local Abbreviation fp_out_monoR := (@DHuA6a_21.fp_out_monoL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                     LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE).
Local Abbreviation tfb_strmR := (@DHuA6a_21.tfb_strmL _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                  LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE).
Local Abbreviation fkeep_agreeR := (@DHuA6a_21.fkeep_agree _ ROM mem S p zp ds flush ra sp RNG HA HF _ AHEAPa L st
                                     LB CI HFRAME HATOP HLIVE TFBITS AMEMCPY FBSAFE).
Local Abbreviation fp_len_equH7 := (DHuA6a_7.fp_len_equH7 ROM mem S p zp ds flush ra sp RNG HA HF).

Local Ltac apartH HH0 i j H :=
  pose proof (apart_ij _ _ _ _ _ _ _ _ _ _ _ HH0 i j ltac:(lia) ltac:(lia)) as H;
  unfold apart, zr_regions in H; cbn [nth fst snd] in H; unfold ds6_SIZE, zsl_SIZE in H.

(** * The tail's model (DSlA6a_32's tail_finL / tail_nfL / tail_noneL) *)
(*                     , zlib 1.4: the model's deflate_tail (spec/zmodel/DeflateBlk.v, fin14) turns finish_started
   into finish_done when nothing is pending and the stream is raw (as DRlA6a_26.tail_finR) *)
Lemma tail_finH : forall s fl, fl = 4 ->
  deflate_tail s fl = (flush_block_only s 1,
                       if cs_avail_out (ds_strm (flush_block_only s 1)) =? 0
                       then (if negb (ds_pending (flush_block_only s 1) =? 0)
                                || negb (ds_wrap (flush_block_only s 1) =? 0) then finish_started else finish_done)
                       else finish_done).
Proof.
  intros s fl ->. unfold deflate_tail. replace (Z.eqb 4 Z_FINISH) with true by reflexivity. cbv beta iota.
  pose proof (DeflSlow6_M_free.flush_block_fst s 1) as E1. pose proof (DeflSlow6_M_free.flush_block_snd s 1) as E2.
  rewrite E1 in E2. destruct (flush_block s 1) as [s' o]. cbn [fst snd] in E1, E2. subst s' o.
  destruct (cs_avail_out (ds_strm (flush_block_only s 1)) =? 0); [|reflexivity].
  destruct (negb (ds_pending (flush_block_only s 1) =? 0) || negb (ds_wrap (flush_block_only s 1) =? 0)); reflexivity.
Qed.

(*                       set_block_start and set_insert keep the wrapper (for the 1.4 finish test) *)
Lemma sbs_wrapH : forall s v, ds_wrap (set_block_start s v) = ds_wrap s.
Proof. intros s v. destruct s; reflexivity. Qed.
Lemma sins_wrapH : forall s v, ds_wrap (set_insert s v) = ds_wrap s.
Proof. intros s v. destruct s; reflexivity. Qed.

Lemma tail_nfH : forall s fl, fl <> 4 -> ds_sym_next s <> 0 ->
  deflate_tail s fl = (flush_block_only s 0,
                       if cs_avail_out (ds_strm (flush_block_only s 0)) =? 0 then need_more else block_done).
Proof.
  intros s fl Hf Hs. unfold deflate_tail, Z_FINISH.
  destruct (Z.eqb_spec fl 4) as [E|E]; [lia|]. destruct (Z.eqb_spec (ds_sym_next s) 0) as [E'|E']; [lia|].
  cbn [negb].
  pose proof (DeflSlow6_M_free.flush_block_fst s 0) as E1. pose proof (DeflSlow6_M_free.flush_block_snd s 0) as E2.
  rewrite E1 in E2. destruct (flush_block s 0) as [s' o]. cbn [fst snd] in E1, E2. subst s' o.
  destruct (cs_avail_out (ds_strm (flush_block_only s 0)) =? 0); reflexivity.
Qed.

Lemma tail_noneH : forall s fl, fl <> 4 -> ds_sym_next s = 0 -> deflate_tail s fl = (s, block_done).
Proof.
  intros s fl Hf Hs. unfold deflate_tail, Z_FINISH. destruct (Z.eqb_spec fl 4) as [E|E]; [lia|]. rewrite Hs.
  reflexivity.
Qed.

(** * Site 1's FLUSH_BLOCK_ONLY(s, 1) (DRlA6a_26.fbt1R's shape): _tr_flush_block (ret f + 0x658) ->
    block_start := strstart, _tr_flush_bits (ret f + 0x6a8) -> len -> the copy (__asan_memcpy, ret f + 0x72c) and its
    stores -> f + 0x7a0.
                        , zlib 1.4: no spill over SP + 176 (the loop state stays over SPLL), s3 = the state's shadow
    byte to the return test; the finish test reads pending and wrap (DHuA6a_8.fin1_blkH): wrap's range comes from the
    loop's break (DHuA6a_25.hbrk_wrapH, through LEXIT), pending's from the flush facts (as DRlA6a_26.fbt1R) *)
Lemma fbt1H : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A ->
  getr regs 10 = zw S -> getr regs 11 = zw (DeflSlow6_6_free.fb_bufp p X) ->
  getr regs 12 = zw (DeflSlow6_6_free.fb_len X) -> getr regs 13 = zw 1 ->
  getr regs 1 = ((waddr! (AddrA.f_deflate_huff + 0x650)) : word) ->
  getr regs 8 = zw ((S + 152) / 2 ^ 3 + 2147450880) -> getr regs 18 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  getr regs 21 = zw (S + 172) -> getr regs 27 = zw S -> getr regs 22 = zw 2147450880 -> getr regs 2 = zw SP ->
  flush_ok X 1 ->
  0 <= ds_wrap X < 2 ^ 31 ->
  exists R mem0' m1' M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_huff + 0x7a0)) : word) M s6a_rom)
    /\ LINV mem0' m1' M (flush_block_only X 1) regs0 /\ KEEP regs0 R
    /\ getr R 27 = zw S /\ getr R 2 = zw SP /\ getr R 19 = zw (S / 2 ^ 3 + 2147450880)
    /\ 0 <= ds_pending (flush_block_only X 1) < 2 ^ 63 /\ 0 <= ds_wrap (flush_block_only X 1) < 2 ^ 31.
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HTP A10 A11 A12 A13 A1 A8 A20 A21 A27 A18 A2 HFO Hwr.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _ & _ & _).
  pose proof HDI as (_ & _ & (Ews & Ehs & Elbs)).
  pose proof (DeflSlow6_1_free.wf_wsz _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as Wws.
  pose proof HFO as HFO'. unfold DeflSlow6_M_free.flush_ok6 in HFO'. rewrite Elbs, Ews in HFO'. cbv zeta in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HB9 & Hroom9 & Hpd & Hpo0 & Hpo1 & Htot).
  destruct (fbdi_atR mem0 m1 m X regs0 regs ((waddr! (AddrA.f_deflate_huff + 0x650)) : word) 1 HL0 HK HTP
              ltac:(apply ret_ok_even; reflexivity) HFO ltac:(lia) A10 A11 A12 A13 A2 A1)
    as (R2 & mem0' & m1' & m' & Hms2 & HL2 & Hfk2 & HK2 & Hfr2).
  set (X8 := tr_flush_block X _ _ 1) in *.
  pose proof HL2 as (HA0' & _ & _ & HDI2 & HAF2 & HSPL2 & _ & _ & _).
  (* block_start := strstart; the bits call's set-up *)
  destruct (DHuA6a_7.fbrT1_blkH ROM mem0' S p zp ds flush ra sp RNG HA0' HF R2 m1' m' X8 HDI2 HAF2 HSPL2
              ltac:(via1 Hfr2; exact A20) ltac:(via1 Hfr2; exact A8) ltac:(via1 Hfr2; exact A21)
              ltac:(via1 Hfr2; exact A27) ltac:(via1 Hfr2; exact A18) ltac:(via1 Hfr2; exact A2) ltac:(lia))
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & K3 & B10 & B9 & B19 & B23 & B1 & Hfr3).
  pose proof (linv_step1 mem0' m1' m' X8 regs0 M3 (set_block_start X8 (ds_strstart X8)) HL2 HDI3 HAF3
                (FKEEP_all _ _ K3) ltac:(dsred; lia)) as HL3.
  assert (HK3 : KEEP regs0 R3) by (apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity).
  set (X9 := set_block_start X8 (ds_strstart X8)) in *.
  pose proof (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0') as HH0.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH0) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA0') as HHI. unfold HIGHMEM_LO, DHUF_FRAME6a, DHUF_FR6a in *.
  apartH HH0 0%nat 1%nat A01. apartH HH0 0%nat 5%nat A05.
  pose proof HL3 as (_ & _ & _ & HDI3' & HAF3' & HSPL3 & _).
  (* _tr_flush_bits *)
  destruct (DeflKitF6a.call_bits6aF ROM mem0' S p zp ds flush ra sp K FR RNG HA0' HF TFBITS R3 m1' M3 X9
              ((waddr! (AddrA.f_deflate_huff + 0x69c)) : word) SP HDI3' HAF3' ltac:(apply ret_ok_even; reflexivity)
              HB9 Hroom9 ltac:(unfold FB_FRAME6a, DHUF_FRAME6a, DHUF_FR6a; lia) B10 B1
              ltac:(via1 Hfr3; via1 Hfr2; exact A2))
    as (R4 & M4 & Hms4 & HDI4 & HAF4 & Hfr4 & Hag4).
  assert (FB1 : forall x, in_franges (Fbits6a S p ds SP) x -> ~ (sp - 288 <= x < sp)).
  { intros x Hx. unfold Fbits6a, FB_FRAME6a in Hx. cbn [in_franges] in Hx. unfold ds6_SIZE in *. lia. }
  pose proof (fkeep_agreeR _ M3 M4 Hag4 FB1) as Kp4.
  assert (HL4 : LINV mem0' m1' M4 (tr_flush_bits X9) regs0).
  { apply (linv_step1 mem0' m1' M3 X9 regs0 M4 _ HL3 HDI4 HAF4 (FKEEP_all M3 M4 Kp4)).
    rewrite tfb_strmR. lia. }
  assert (HK4 : KEEP regs0 R4) by (apply (KEEP_via _ _ _ _ HK3 Hfr4); reflexivity).
  pose proof (tfb_strmR X9) as ES.
  set (X10 := tr_flush_bits X9) in *.
  pose proof HDI4 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC4) & _). pose proof HC4 as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (DeflSlow6_1_free.wf_ao _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH0)) as Wao.
  pose proof (fp_len_equH7 X10 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  pose proof HL4 as (_ & _ & _ & _ & _ & HSPL4 & _).
  (*                     , zlib 1.4: the two values the finish test reads (DRlA6a_26.fbt1R's Pfb / Wfb) *)
  assert (PW : 0 <= ds_pending (flush_block_only X 1) < 2 ^ 63 /\ 0 <= ds_wrap (flush_block_only X 1) < 2 ^ 31).
  { assert (Pfb : 0 <= ds_pending (flush_pending X9) < 2 ^ 63).
    { rewrite DeflM.flush_pending_eq. cbv zeta. fold X10.
      destruct (Z.eqb_spec (fp_len X10) 0); cbv iota; [lia|].
      rewrite DeflSlow6_9p.fptail_pending6p. lia. }
    assert (Wfb : 0 <= ds_wrap (flush_pending X9) < 2 ^ 31).
    { rewrite DeflM.flush_pending_eq. cbv zeta. fold X10.
      destruct (fp_len X10 =? 0); cbv iota; [| rewrite DeflSlow6_9p.fptail_wrap6p];
        unfold X10; rewrite DeflSlow6_9p.tfbits_wrap6p; unfold X9; rewrite sbs_wrapH; unfold X8;
        rewrite DeflSlow6_9p.tfb_wrap6p; exact Hwr. }
    rewrite fbo_fpR. split; [exact Pfb | exact Wfb]. }
  (* the goal without the two bounds; then PW *)
  cut (exists R mem0' m1' M,
         mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
                (mkst R ((waddr! (AddrA.f_deflate_huff + 0x7a0)) : word) M s6a_rom)
         /\ LINV mem0' m1' M (flush_block_only X 1) regs0 /\ KEEP regs0 R
         /\ getr R 27 = zw S /\ getr R 2 = zw SP /\ getr R 19 = zw (S / 2 ^ 3 + 2147450880)).
  { intros (R & mem0'' & m1'' & M & G1 & G2 & G3 & G4 & G5 & G6). exists R, mem0'', m1'', M.
    split; [exact G1|]. split; [exact G2|]. split; [exact G3|]. split; [exact G4|]. split; [exact G5|].
    split; [exact G6 | exact PW]. }
  clear PW.
  (* the length and the dispatch (zlib 1.4: no frame spill, the memory stays M4) *)
  destruct (DHuA6a_7.fpcT1_blkH ROM mem0' S p zp ds flush ra sp RNG HA0' HF R4 m1' M4 X10 HDI4 HAF4 HSPL4
              ltac:(via1 Hfr4; exact B9) ltac:(via1 Hfr4; via1 Hfr3; via1 Hfr2; exact A18)
              ltac:(via1 Hfr4; exact B19) ltac:(via1 Hfr4; exact B23)
              ltac:(via1 Hfr4; via1 Hfr3; via1 Hfr2; exact A27)
              ltac:(via1 Hfr4; via1 Hfr3; via1 Hfr2; exact A2) ltac:(lia) ltac:(lia))
    as (R5 & Hms5 & T0 & TN & Hfr5).
  assert (HK5 : KEEP regs0 R5) by (apply (KEEP_via _ _ _ _ HK4 Hfr5); reflexivity).
  rewrite fbo_fpR. fold X8. fold X9. rewrite DeflM.flush_pending_eq. cbv zeta. fold X10.
  unfold DHuA6a_7.fpcT1_pcH in Hms5.
  revert Hms5. destruct (Z.eqb_spec (fp_len X10) 0) as [Hz|Hnz]; intros Hms5.
  - (* nothing to copy *)
    destruct (T0 Hz) as (F27 & F2 & F19).
    exists R5, mem0', m1', M4. split.
    { eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
    split; [exact HL4|]. split; [exact HK5|]. split; [exact F27|]. split; [exact F2 | exact F19].
  - destruct (TN Hnz) as (D10 & D11 & D12 & D1 & BF).
    assert (FO0 : olenX X9 <= olenX (fp_tail X10 (fp_len X10))).
    { pose proof (fp_out_monoR X9) as F. rewrite DeflM.flush_pending_eq in F. cbv zeta in F. fold X10 in F.
      replace (fp_len X10 =? 0) with false in F by (symmetry; apply Z.eqb_neq; exact Hnz). lia. }
    remember (Z.to_nat (fp_len X10)) as n eqn:En. assert (EL : fp_len X10 = Z.of_nat n) by lia.
    rewrite EL in *. cbv iota.
    pose proof BF as (E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E2).
    (* __asan_memcpy *)
    destruct (DeflKitF6a.call_amc6aF ROM mem0' S p zp ds flush ra sp K FR RNG HA0' HF AMEMCPY R5 m1' M4 X10 n
                ((waddr! (AddrA.f_deflate_huff + 0x714)) : word) SP
                HDI4 HAF4 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold AM_STK, DHUF_FRAME6a, DHUF_FR6a; lia) D1 E2 D10 D11 D12)
      as (R6 & M6' & Hms6 & Hag6 & C10 & C2 & Hfr6 & HGR6).
    destruct (fp_copy_tailR mem0' m1' M4 M6' X10 n HA0' HDI4 HAF4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) Hag6 HGR6)
      as (HDI6 & HAF6 & K46 & HDI7 & HAF7 & K47).
    assert (KF46 : FKEEP M4 M6') by (apply FKEEP_all; intros a w v Hc Ha1 Ha2; apply K46; [exact Hc | lia | lia]).
    pose proof (SPLL_keep2 M4 M6' HSPL4 KF46) as HSPL6.
    destruct (DHuA6a_7.fpdT1_blkH ROM mem0' S p zp ds flush ra sp RNG HA0' HF R6 _ M6' X10 (Z.of_nat n) HDI6 HAF6
                HSPL6 ltac:(unfold DHuA6a_7.FPDTREGSH; repeat split; via1 Hfr6; assumption)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R7 & Hms7 & (F27 & F2 & F19) & Hfr7).
    exists R7, mem0', m1', (fp_towerL M6' X10 (Z.of_nat n)). split.
    { eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|].
      eapply mstepsF_trans; [exact Hms6 | exact Hms7]. }
    split.
    { apply (linv_step1 mem0' m1' M4 X10 regs0 _ _ HL4 HDI7 HAF7).
      - apply FKEEP_all. intros a w v Hc Ha1 Ha2. apply K47; [exact Hc | lia | lia].
      - rewrite ES. exact FO0. }
    split; [apply (KEEP_via _ _ _ _ (KEEP_via _ _ _ _ HK5 Hfr6 eq_refl eq_refl) Hfr7); reflexivity|].
    split; [exact F27|]. split; [exact F2 | exact F19].
Qed.

(** * Site 0's FLUSH_BLOCK_ONLY(s, 0) (DRlA6a_26.fbt0R's shape): _tr_flush_block (ret f + 0x810) ->
    block_start := strstart, _tr_flush_bits (ret f + 0x860) -> len -> the copy (__asan_memcpy, ret f + 0x8e4) and its
    stores -> f + 0x984.
                        , zlib 1.4: no spill over SP + 176 (the loop state stays over SPLL), s3 = the state's shadow
    byte to the return test *)
Lemma fbt0H : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A ->
  getr regs 10 = zw S -> getr regs 11 = zw (DeflSlow6_6_free.fb_bufp p X) ->
  getr regs 12 = zw (DeflSlow6_6_free.fb_len X) -> getr regs 13 = zw 0 ->
  getr regs 1 = ((waddr! (AddrA.f_deflate_huff + 0x834)) : word) ->
  getr regs 8 = zw ((S + 152) / 2 ^ 3 + 2147450880) -> getr regs 18 = zw ((S + 172) / 2 ^ 3 + 2147450880) ->
  getr regs 21 = zw (S + 172) -> getr regs 27 = zw S -> getr regs 22 = zw 2147450880 -> getr regs 2 = zw SP ->
  flush_ok X 0 ->
  exists R mem0' m1' M,
    mstepsF s6a_segs RNG (mkst regs ((waddr! AddrA.f__tr_flush_block) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_huff + 0x984)) : word) M s6a_rom)
    /\ LINV mem0' m1' M (flush_block_only X 0) regs0 /\ KEEP regs0 R
    /\ getr R 27 = zw S /\ getr R 2 = zw SP /\ getr R 19 = zw (S / 2 ^ 3 + 2147450880).
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HTP A10 A11 A12 A13 A1 A8 A20 A21 A27 A18 A2 HFO.
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _ & _ & _).
  pose proof HDI as (_ & _ & (Ews & Ehs & Elbs)).
  pose proof (DeflSlow6_1_free.wf_wsz _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as Wws.
  pose proof HFO as HFO'. unfold DeflSlow6_M_free.flush_ok6 in HFO'. rewrite Elbs, Ews in HFO'. cbv zeta in HFO'.
  destruct HFO' as (_ & _ & Hsb & Hbs & Hstr & Hs31 & _ & Hstr8 & HB9 & Hroom9 & Hpd & Hpo0 & Hpo1 & Htot).
  destruct (fbdi_atR mem0 m1 m X regs0 regs ((waddr! (AddrA.f_deflate_huff + 0x834)) : word) 0 HL0 HK HTP
              ltac:(apply ret_ok_even; reflexivity) HFO ltac:(lia) A10 A11 A12 A13 A2 A1)
    as (R2 & mem0' & m1' & m' & Hms2 & HL2 & Hfk2 & HK2 & Hfr2).
  set (X8 := tr_flush_block X _ _ 0) in *.
  pose proof HL2 as (HA0' & _ & _ & HDI2 & HAF2 & HSPL2 & _ & _ & _).
  (* block_start := strstart; the bits call's set-up *)
  destruct (DHuA6a_7.fbrT0_blkH ROM mem0' S p zp ds flush ra sp RNG HA0' HF R2 m1' m' X8 HDI2 HAF2 HSPL2
              ltac:(via1 Hfr2; exact A20) ltac:(via1 Hfr2; exact A8) ltac:(via1 Hfr2; exact A21)
              ltac:(via1 Hfr2; exact A27) ltac:(via1 Hfr2; exact A18) ltac:(via1 Hfr2; exact A2) ltac:(lia))
    as (R3 & M3 & Hms3 & HDI3 & HAF3 & K3 & B10 & B9 & B19 & B23 & B1 & Hfr3).
  pose proof (linv_step1 mem0' m1' m' X8 regs0 M3 (set_block_start X8 (ds_strstart X8)) HL2 HDI3 HAF3
                (FKEEP_all _ _ K3) ltac:(dsred; lia)) as HL3.
  assert (HK3 : KEEP regs0 R3) by (apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity).
  set (X9 := set_block_start X8 (ds_strstart X8)) in *.
  pose proof (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0') as HH0.
  pose proof (region_facts _ _ _ _ _ _ _ _ _ _ _ HH0) as (Hsp & HS & HW & HPV & HHD & HPB & Hstrm & HOUT & HIN).
  pose proof (dka_hi _ _ _ _ _ _ _ _ _ _ _ HA0') as HHI. unfold HIGHMEM_LO, DHUF_FRAME6a, DHUF_FR6a in *.
  apartH HH0 0%nat 1%nat A01. apartH HH0 0%nat 5%nat A05.
  pose proof HL3 as (_ & _ & _ & HDI3' & HAF3' & HSPL3 & _).
  (* _tr_flush_bits *)
  destruct (DeflKitF6a.call_bits6aF ROM mem0' S p zp ds flush ra sp K FR RNG HA0' HF TFBITS R3 m1' M3 X9
              ((waddr! (AddrA.f_deflate_huff + 0x880)) : word) SP HDI3' HAF3' ltac:(apply ret_ok_even; reflexivity)
              HB9 Hroom9 ltac:(unfold FB_FRAME6a, DHUF_FRAME6a, DHUF_FR6a; lia) B10 B1
              ltac:(via1 Hfr3; via1 Hfr2; exact A2))
    as (R4 & M4 & Hms4 & HDI4 & HAF4 & Hfr4 & Hag4).
  assert (FB1 : forall x, in_franges (Fbits6a S p ds SP) x -> ~ (sp - 288 <= x < sp)).
  { intros x Hx. unfold Fbits6a, FB_FRAME6a in Hx. cbn [in_franges] in Hx. unfold ds6_SIZE in *. lia. }
  pose proof (fkeep_agreeR _ M3 M4 Hag4 FB1) as Kp4.
  assert (HL4 : LINV mem0' m1' M4 (tr_flush_bits X9) regs0).
  { apply (linv_step1 mem0' m1' M3 X9 regs0 M4 _ HL3 HDI4 HAF4 (FKEEP_all M3 M4 Kp4)).
    rewrite tfb_strmR. lia. }
  assert (HK4 : KEEP regs0 R4) by (apply (KEEP_via _ _ _ _ HK3 Hfr4); reflexivity).
  pose proof (tfb_strmR X9) as ES.
  set (X10 := tr_flush_bits X9) in *.
  pose proof HDI4 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC4) & _). pose proof HC4 as (_ & _ & _ & _ & Eout & Hao & Hol).
  pose proof (DeflSlow6_1_free.wf_ao _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ HH0)) as Wao.
  pose proof (fp_len_equH7 X10 ltac:(lia) ltac:(lia)) as (_ & Hfl1 & Hfl2).
  pose proof HL4 as (_ & _ & _ & _ & _ & HSPL4 & _).
  (* the length and the dispatch (zlib 1.4: no frame spill, the memory stays M4) *)
  destruct (DHuA6a_7.fpcT0_blkH ROM mem0' S p zp ds flush ra sp RNG HA0' HF R4 m1' M4 X10 HDI4 HAF4 HSPL4
              ltac:(via1 Hfr4; exact B9) ltac:(via1 Hfr4; via1 Hfr3; via1 Hfr2; exact A18)
              ltac:(via1 Hfr4; exact B19) ltac:(via1 Hfr4; exact B23)
              ltac:(via1 Hfr4; via1 Hfr3; via1 Hfr2; exact A27)
              ltac:(via1 Hfr4; via1 Hfr3; via1 Hfr2; exact A2) ltac:(lia) ltac:(lia))
    as (R5 & Hms5 & T0 & TN & Hfr5).
  assert (HK5 : KEEP regs0 R5) by (apply (KEEP_via _ _ _ _ HK4 Hfr5); reflexivity).
  rewrite fbo_fpR. fold X8. fold X9. rewrite DeflM.flush_pending_eq. cbv zeta. fold X10.
  unfold DHuA6a_7.fpcT0_pcH in Hms5.
  revert Hms5. destruct (Z.eqb_spec (fp_len X10) 0) as [Hz|Hnz]; intros Hms5.
  - (* nothing to copy *)
    destruct (T0 Hz) as (F27 & F2 & F19).
    exists R5, mem0', m1', M4. split.
    { eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
    split; [exact HL4|]. split; [exact HK5|]. split; [exact F27|]. split; [exact F2 | exact F19].
  - destruct (TN Hnz) as (D10 & D11 & D12 & D1 & BF).
    assert (FO0 : olenX X9 <= olenX (fp_tail X10 (fp_len X10))).
    { pose proof (fp_out_monoR X9) as F. rewrite DeflM.flush_pending_eq in F. cbv zeta in F. fold X10 in F.
      replace (fp_len X10 =? 0) with false in F by (symmetry; apply Z.eqb_neq; exact Hnz). lia. }
    remember (Z.to_nat (fp_len X10)) as n eqn:En. assert (EL : fp_len X10 = Z.of_nat n) by lia.
    rewrite EL in *. cbv iota.
    pose proof BF as (E8 & E9 & E18 & E19 & E20 & E21 & E22 & E23 & E24 & E25 & E26 & E27 & E2).
    (* __asan_memcpy *)
    destruct (DeflKitF6a.call_amc6aF ROM mem0' S p zp ds flush ra sp K FR RNG HA0' HF AMEMCPY R5 m1' M4 X10 n
                ((waddr! (AddrA.f_deflate_huff + 0x8f8)) : word) SP
                HDI4 HAF4 ltac:(apply ret_ok_even; reflexivity) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(unfold AM_STK, DHUF_FRAME6a, DHUF_FR6a; lia) D1 E2 D10 D11 D12)
      as (R6 & M6' & Hms6 & Hag6 & C10 & C2 & Hfr6 & HGR6).
    destruct (fp_copy_tailR mem0' m1' M4 M6' X10 n HA0' HDI4 HAF4 ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)
                ltac:(lia) ltac:(lia) ltac:(lia) Hag6 HGR6)
      as (HDI6 & HAF6 & K46 & HDI7 & HAF7 & K47).
    assert (KF46 : FKEEP M4 M6') by (apply FKEEP_all; intros a w v Hc Ha1 Ha2; apply K46; [exact Hc | lia | lia]).
    pose proof (SPLL_keep2 M4 M6' HSPL4 KF46) as HSPL6.
    destruct (DHuA6a_7.fpdT0_blkH ROM mem0' S p zp ds flush ra sp RNG HA0' HF R6 _ M6' X10 (Z.of_nat n) HDI6 HAF6
                HSPL6 ltac:(unfold DHuA6a_7.FPDTREGSH; repeat split; via1 Hfr6; assumption)
                ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia))
      as (R7 & Hms7 & (F27 & F2 & F19) & Hfr7).
    exists R7, mem0', m1', (fp_towerL M6' X10 (Z.of_nat n)). split.
    { eapply mstepsF_trans; [exact Hms2|]. eapply mstepsF_trans; [exact Hms3|].
      eapply mstepsF_trans; [exact Hms4|]. eapply mstepsF_trans; [exact Hms5|].
      eapply mstepsF_trans; [exact Hms6 | exact Hms7]. }
    split.
    { apply (linv_step1 mem0' m1' M4 X10 regs0 _ _ HL4 HDI7 HAF7).
      - apply FKEEP_all. intros a w v Hc Ha1 Ha2. apply K47; [exact Hc | lia | lia].
      - rewrite ES. exact FO0. }
    split; [apply (KEEP_via _ _ _ _ (KEEP_via _ _ _ _ HK5 Hfr6 eq_refl eq_refl) Hfr7); reflexivity|].
    split; [exact F27|]. split; [exact F2 | exact F19].
Qed.

(** * The tail (DRlA6a_26.tail_runR's shape): f + 0x580 with flush != Z_NO_FLUSH -> insert := 0, then Z_FINISH ?
    FLUSH_BLOCK(s, 1) : (sym_next == 0 ? block_done : FLUSH_BLOCK(s, 0)), to the epilogue f + 0x9a4; the loop state at
    the end has SPLL (no flush) or SPLLT (after a flush's spill over SP + 176) *)
Lemma tail_runH : forall mem0 m1 m X regs0 regs,
  LINV mem0 m1 m X regs0 -> KEEP regs0 regs -> getr regs0 4 = zw RTlsA.RATP_A -> HREGSL regs -> flush <> 0 ->
  DeflHuff6u_M.htail_ok FBSAFE X flush ->
  (*                     , zlib 1.4: the wrapper at the break (LEXIT, from DHuA6a_25.hbrk_wrapH), for the Z_FINISH
     return test (DHuA6a_8.fin1_blkH; fbt1H derives the flushed state's pending and wrap) *)
  0 <= ds_wrap X < 2 ^ 31 ->
  exists R mem0' m1' M (SPL : (word -> option byte) -> Prop),
    mstepsF s6a_segs RNG (mkst regs ((waddr! (AddrA.f_deflate_huff + 0x578)) : word) m s6a_rom)
           (mkst R ((waddr! (AddrA.f_deflate_huff + 0x9b4)) : word) M s6a_rom)
    /\ DHuA6a_20.LINVg ROM mem S p zp ds flush ra sp RNG AHEAPa L st LB SPL mem0' m1' M
         (fst (deflate_tail (set_insert X 0) flush)) regs0
    /\ KEEP regs0 R
    /\ getr R 10 = zw (bs_code (snd (deflate_tail (set_insert X 0) flush))) /\ getr R 2 = zw SP.
Proof.
  intros mem0 m1 m X regs0 regs HL0 HK HTP HRG HF0 HT HWX.
  pose proof HWX as HWT. rewrite <- (sins_wrapH X 0) in HWT.
  unfold DeflHuff6u_M.htail_ok in HT. cbv zeta in HT.
  destruct HT as (Hstr2 & Hbs2 & Hsn2 & HFIN & HFBT).
  pose proof HL0 as (HA0 & _ & _ & HDI & HAF & HSPL & _).
  destruct (DHuA6a_6.tl_blkH ROM mem0 S p zp ds flush ra sp RNG HA0 HF regs m1 m X HDI HAF HSPL HRG)
    as (R1 & M1 & Hms1 & HDI1 & HAF1 & K1 & HRG1 & _ & Hfr1).
  unfold DHuA6a_6.tl_stH, DHuA6a_6.tl_pcH in HDI1, Hms1.
  rewrite (proj2 (Z.eqb_neq flush 0) HF0) in HDI1, Hms1.
  assert (EXo : ds_strm (set_insert X 0) = ds_strm X) by (dsred; reflexivity).
  pose proof (linv_step1 mem0 m1 m X regs0 M1 (set_insert X 0) HL0 HDI1 HAF1 (FKEEP_all _ _ K1)
                ltac:(rewrite EXo; lia)) as HL1.
  assert (HK1 : KEEP regs0 R1) by (apply (KEEP_via _ _ _ _ HK Hfr1); reflexivity).
  pose proof HL1 as (_ & _ & _ & HDI1' & HAF1' & HSPL1 & _).
  pose proof HRG1 as (Q8 & Q9 & Q18 & Q19 & Q20 & Q21 & Q22 & Q23 & Q24 & Q25 & Q26 & Q27 & Q28 & Q15 & Q2).
  revert Hms1. destruct (Z.eqb_spec flush 4) as [F4|F4]; intros Hms1.
  - (* Z_FINISH: FLUSH_BLOCK(s, 1), then finish_started / finish_done *)
    rewrite (tail_finH _ flush F4).
    destruct (DHuA6a_6.fb1_blkH ROM mem0 S p zp ds flush ra sp RNG HA0 HF R1 m1 M1 (set_insert X 0) HDI1' HAF1' HSPL1
                HRG1 ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & A10 & A11 & A12 & A13 & A1 & A8 & Hfr2).
    assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity).
    destruct (fbt1H mem0 m1 M1 (set_insert X 0) regs0 R2 HL1 HK2 HTP A10 A11 A12 A13 A1 A8
                ltac:(via1 Hfr2; exact Q20) ltac:(via1 Hfr2; exact Q21) ltac:(via1 Hfr2; exact Q27)
                ltac:(via1 Hfr2; exact Q18) ltac:(via1 Hfr2; exact Q2) (HFIN F4) HWT)
      as (R3 & mem0' & m1' & M3 & Hms3 & HL3 & HK3 & C27 & C2 & C19 & Hpdb & Hwr).
    (* the flushed state as an opaque variable before any unfold / cbn at it *)
    revert HL3 Hpdb Hwr. generalize (flush_block_only (set_insert X 0) 1) as X5. intros X5 HL3 Hpdb Hwr. cbn [fst snd].
    pose proof HL3 as (HA3 & _ & _ & HDI3 & HAF3 & HSPL3 & _).
    pose proof HDI3 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC3) & _). pose proof HC3 as (_ & _ & _ & _ & Eout & Hao & Hol).
    pose proof (DeflSlow6_1_free.wf_ao _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as Wao.
    destruct (DHuA6a_8.fin1_blkH ROM mem0' S p zp ds flush ra sp RNG HA3 HF R3 m1' M3 X5 HDI3 HAF3 HSPL3 C27 C2
                C19 ltac:(lia) Hpdb Hwr)
      as (R4 & Hms4 & D10 & Hfr4).
    (*                     , zlib 1.4: no spill over SP + 176, the loop state stays over SPLL *)
    exists R4, mem0', m1', M3, (DHuA6a_1.SPLL S flush sp). split.
    { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
      eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
    split; [exact HL3|]. split; [apply (KEEP_via _ _ _ _ HK3 Hfr4); reflexivity|].
    split; [| via1 Hfr4; exact C2].
    rewrite D10. repeat match goal with |- context [if ?b then _ else _] => destruct b end; reflexivity.
  - (* not Z_FINISH *)
    destruct (DHuA6a_6.tn_blkH ROM mem0 S p zp ds flush ra sp RNG HA0 HF R1 m1 M1 (set_insert X 0) HDI1' HAF1' HSPL1
                HRG1 ltac:(lia) ltac:(lia) ltac:(lia))
      as (R2 & Hms2 & NN & NFB & Hfr2).
    assert (HK2 : KEEP regs0 R2) by (apply (KEEP_via _ _ _ _ HK1 Hfr2); reflexivity).
    unfold DHuA6a_6.tn_pcH in Hms2.
    revert Hms2. destruct (Z.eqb_spec (ds_sym_next (set_insert X 0)) 0) as [N0|N0]; intros Hms2.
    + (* nothing to flush: block_done *)
      rewrite (tail_noneH _ flush F4 N0). cbn [fst snd].
      destruct (DHuA6a_8.one_blkH ROM mem0 S p zp ds flush ra sp RNG HA0 HF R2 M1 ltac:(via1 Hfr2; exact Q2))
        as (R3 & Hms3 & O10 & Hfr3).
      exists R3, mem0, m1, M1, (DHuA6a_1.SPLL S flush sp). split.
      { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2 | exact Hms3]. }
      split; [exact HL1|]. split; [apply (KEEP_via _ _ _ _ HK2 Hfr3); reflexivity|].
      split; [exact O10 | via1 Hfr3; via1 Hfr2; exact Q2].
    + (* FLUSH_BLOCK(s, 0), then need_more / block_done *)
      rewrite (tail_nfH _ flush F4 N0).
      destruct (NFB N0) as (A10 & A11 & A12 & A13 & A1 & A8).
      destruct (fbt0H mem0 m1 M1 (set_insert X 0) regs0 R2 HL1 HK2 HTP A10 A11 A12 A13 A1 A8
                  ltac:(via1 Hfr2; exact Q20) ltac:(via1 Hfr2; exact Q21) ltac:(via1 Hfr2; exact Q27)
                  ltac:(via1 Hfr2; exact Q18) ltac:(via1 Hfr2; exact Q2) (HFBT F4 N0))
        as (R3 & mem0' & m1' & M3 & Hms3 & HL3 & HK3 & C27 & C2 & C19).
      revert HL3. generalize (flush_block_only (set_insert X 0) 0) as X5. intros X5 HL3. cbn [fst snd].
      pose proof HL3 as (HA3 & _ & _ & HDI3 & HAF3 & HSPL3 & _).
      pose proof HDI3 as (_ & (_ & _ & _ & _ & _ & _ & _ & HC3) & _). pose proof HC3 as (_ & _ & _ & _ & Eout & Hao & Hol).
      pose proof (DeflSlow6_1_free.wf_ao _ (dsh_wf _ _ _ _ _ _ _ _ _ _ _ (dka_h _ _ _ _ _ _ _ _ _ _ _ HA0))) as Wao.
      destruct (DHuA6a_8.tnt_blkH ROM mem0' S p zp ds flush ra sp RNG HA3 HF R3 m1' M3 X5 HDI3 HAF3 HSPL3 C27 C2
                  C19 ltac:(lia))
        as (R4 & Hms4 & Z10 & Hfr4).
      assert (HK4 : KEEP regs0 R4) by (apply (KEEP_via _ _ _ _ HK3 Hfr4); reflexivity).
      unfold DHuA6a_8.tnt_pcH in Hms4.
      revert Hms4. destruct (Z.eqb_spec (cs_avail_out (ds_strm X5)) 0) as [Az|Anz]; intros Hms4.
      * exists R4, mem0', m1', M3, (DHuA6a_1.SPLL S flush sp). split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
          eapply mstepsF_trans; [exact Hms3 | exact Hms4]. }
        split; [exact HL3|]. split; [exact HK4|]. split; [exact (Z10 Az) | via1 Hfr4; exact C2].
      * destruct (DHuA6a_8.one_blkH ROM mem0' S p zp ds flush ra sp RNG HA3 HF R4 M3 ltac:(via1 Hfr4; exact C2))
          as (R5 & Hms5 & O10 & Hfr5).
        exists R5, mem0', m1', M3, (DHuA6a_1.SPLL S flush sp). split.
        { eapply mstepsF_trans; [exact Hms1|]. eapply mstepsF_trans; [exact Hms2|].
          eapply mstepsF_trans; [exact Hms3|]. eapply mstepsF_trans; [exact Hms4 | exact Hms5]. }
        split; [exact HL3|]. split; [apply (KEEP_via _ _ _ _ HK4 Hfr5); reflexivity|].
        split; [exact O10 | via1 Hfr5; via1 Hfr4; exact C2].
Qed.

End Walk.
End FXG.
