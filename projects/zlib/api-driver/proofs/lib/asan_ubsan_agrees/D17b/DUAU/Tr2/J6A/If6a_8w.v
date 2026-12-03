(*                     , speed helper of           (                            ,             writer          , speed
   helper          ): the FILE split of J6A/If6a_8 (base         , 88.8 s seat user): this text holds wtrip2aA's proof
   VERBATIM as wtrip2aA_h (statement unchanged), so J6A/If6a_8 proves wtrip2aA by `exact`. The Requires and the Section
   header (Context, Variables, Lets, Local Notations, Local Ltacs, the zify setter and its reset) are If6a_8's VERBATIM.
   Per-case cut (          YES          ; the Qed was 1.94 s): the 8 cases of wtrip2aA_h are the Section lemmas wtrip2aA_c1
   .. wtrip2aA_c8, each `clear_layout` (moved here from wtrip2aA_h's setup: a pinned case lemma depends on the Lets it
   clears) then the ONE case script the text ran per case (its run, its
   5 obligation closers, its 3 closers, the tail); each statement is the full context and goal at the case (tools/
               ), its two code addresses written back as waddr! symbol + offset; pins from their own Suggest lists. *)
From Stdlib Require Import ZArith NArith List Lia Bool.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU Require AddrAU.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.Lib Require Import AddrEval.
From LinuxProcessSemantics.LinuxProcessSem Require Import BvBase RiscvSemantics MemImageType State Run.
From LinuxProcessSemantics.Riscv Require Import Prelude Instr Decode DecodeC Sem.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees Require Import PropExec CatExec CatSim SeqExec StoreOk Hoare StepTac.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1 Require Import SymEx2Expr SymEx2 SymEx2Tac MemRel SymAux RomRead.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel Require Import Prog ZIface InflateState InflateFast Inftrees.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import Segs6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowE1. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A Require Import ShadowSym.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import ShadowA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2 Require Import LayoutA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S Require Import ISLayout InflMem InffastModel InffastSafe.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InffastCtxa. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpeca. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfSpec6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import InflRod6a. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import IfShA. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_1.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import UbChkA.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_2.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_3.
From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_4. From OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A Require Import If6a_4Wk.
Import ListNotations.
Local Open Scope Z_scope.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(false).
Unset Lia Cache. Unset Nia Cache. Unset Nra Cache.
Ltac symex_auto ::=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia;
  try solve [ reflexivity | assumption | symex_ret_auto | symex_read_auto | symex_store_auto | symex_sok_auto | lia | split; lia ].
Section FXG. Context {fx : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.FPState}.

Section Walk.
Context {mem : word -> option byte} {sp : Z} {ra : word}
        {s : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.inflate_state} {c : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.icall} {r : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.iregs}
        {ZP S I0 P0 WB : Z}.
Variable C : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.iff_pre OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.ROD6a_LO OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.ROD6a_HI OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.IMG6a_TOP mem sp ra s c r ZP S I0 P0 WB.
Local Notation X := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_of s c r).
Local Notation IN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c)).
Local Notation ON := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)).
Local Notation WN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s)).
Local Notation LC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)).
Local Notation DC := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.J6S.ISLayout.codeptr_addr OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s)).
Local Notation LCN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ctab_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lencode s)).
Local Notation DCN := (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ctab_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distcode s)).
Variable A : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ffshA OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp ZP S I0 P0 WB (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_input c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)) (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s)) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a.
Let Hret := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_ret C.
Let Hzin := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_zs_in C. Let Hzain := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_zs_ain C. Let Hzout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_zs_out C. Let Hzaout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_zs_aout C. Let Hzst := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_zs_state C.
Let Hsc := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_scalars C. Let Hcodes := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_codes C. Let Hcodes_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_codes_b C.
Let Hwin := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_win C. Let Hwin_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_win_b C. Let Hinp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_in C. Let Hinp_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_in_b C.
Let Hout := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_out C. Let Hout_b := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_out_b C. Let Hrod := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_rod C.
Let Hsp0 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.img_hi <= sp := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_sp C). Let Hsp1 : sp + 272 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_sp C).
Let HZP0 : 0 < ZP := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_ZP C). Let HZP1 : ZP + 112 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_ZP C).
Let HS0 : 0 < S := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_S C). Let HS1 : S + 7176 < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_S C).
Let HI0 : 0 <= I0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_I0 C). Let HI1 : I0 + IN < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_I0 C).
Let HP0 : 0 < P0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_P0 C). Let HP1 : P0 + ON < 2 ^ 63 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_P0 C).
Let HW0 : 0 <= WB := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_WB C). Let HWN0 : 0 <= WN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_WB C)). Let HW1 : WB + WN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_WB C)).
Let Hd_spZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_spZ C. Let Hd_spS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_spS C. Let Hd_spI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_spI C. Let Hd_spP := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_spP C. Let Hd_spW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_spW C.
Let Hd_PZ := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_PZ C. Let Hd_PS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_PS C. Let Hd_PI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_PI C. Let Hd_PW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_PW C.
Let Hd_ZS := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_ZS C. Let Hd_ZI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_ZI C. Let Hd_ZW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_ZW C. Let Hd_SI := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_SI C. Let Hd_SW := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_d_SW C.
Let Hmap_sp := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_map_sp C. Let Hmap_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_map_P C. Let Hmap_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_map_Z C. Let Hmap_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_map_S C.
Let Hnin0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_in C)). Let Hnin1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_in c <= IN := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_in C)).
Let Hain0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_in C)). Let Hain1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_in c < 2 ^ 32 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_in C)).
Let Hnout0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_out C). Let Haout0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_out C)).
Let Hroom : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c + OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c <= ON := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_out C)).
Let Hbeg0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_start C). Let Hbeg1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_start C).
Let HON : ON < 2 ^ 32 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_room C.
Let Hhold0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_hold C). Let Hhold1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_hold C).
Let Hbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_bits C). Let Hbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_bits s < 64 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_bits C).
Let Hwsize0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_w C)). Let Hwsize1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wsize s < 2 ^ 31 := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_w C)).
Let Hwhave0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s := proj1 (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_w C))). Let Hwhave1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_whave s < 2 ^ 31 := proj2 (proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_w C))).
Let Hwnext0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s := proj1 (proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_w C))). Let Hwnext1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_wnext s < 2 ^ 31 := proj2 (proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_w C))).
Let Hlenbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s := proj1 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_lb C)). Let Hlenbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s <= 15 := proj2 (proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_lb C)).
Let Hdistbits0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_lb C)). Let Hdistbits1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s <= 15 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_lb C)).
Let Hsane0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_sane C). Let Hsane1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_sane s < 2 ^ 31 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_sane C).
Let Hlmask0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_lmask_range C). Let Hlmask1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X < 65536 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_lmask_range C).
Let Hdmask0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_dmask_range C). Let Hdmask1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X < 65536 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_dmask_range C).
Let Hlast0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_last X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_last_range C). Let Hlast1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_last X <= IN + 2 ^ 32 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_last_range C).
Let Hend0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_end X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_end_range C). Let Hend1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_end X <= ON + 2 ^ 32 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_end_range C).
Let Hxbeg0 : 0 <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_beg_range C). Let Hxbeg1 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X <= OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_beg_range C).
Let HLC0 : 0 <= LC := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.lc_bounds C). Let HLCN0 : 0 <= LCN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.lc_bounds C)). Let HLC1 : LC + 4 * LCN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.lc_bounds C)).
Let HDC0 : 0 <= DC := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.dc_bounds C). Let HDCN0 : 0 <= DCN := proj1 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.dc_bounds C)). Let HDC1 : DC + 4 * DCN < 2 ^ 63 := proj2 (proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.dc_bounds C)).
Let Hhold64 : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_hold s < 2 ^ 64 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.hold_lt64 C.
Let Hpow_lb0 : 1 <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.lenbits_pow C). Let Hpow_lb1 : 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s <= 32768 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.lenbits_pow C).
Let Hpow_db0 : 1 <= 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.distbits_pow C). Let Hpow_db1 : 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s <= 32768 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.distbits_pow C).
Let Hlmask_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_lmask X = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s - 1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_lmask_eq C. Let Hdmask_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_dmask X = 2 ^ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_distbits s - 1 := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_dmask_eq C.
Let Hbeg_eq : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_beg X = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_next_out c - (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ir_out r - OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_avail_out c) := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ffx_beg_eq C.
Let HalZ : ZP mod 8 = 0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_align C). Let HalS : S mod 8 = 0 := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_align C).
Let HI17 : 0 < I0 := proj1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_hi C).
Let HWpos : 0 < WN -> 0 < WB := proj2 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_hi C).
Let Hrng_f := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_f _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_Z := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_Z _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_S := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_S _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_I := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_I _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_P := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_P _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_W := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_W _ _ _ _ _ _ _ _ _ _ _ _ _ A.
Let Hrng_L := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_L _ _ _ _ _ _ _ _ _ _ _ _ _ A. Let Hrng_D := OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.fr_D _ _ _ _ _ _ _ _ _ _ _ _ _ A.

Local Ltac side :=
  lazymatch goal with
  | |- @ex _ _ => fail
  | |- _ =>
    rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
    first [ sep_solve
          | match goal with H : OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ |- OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr ?rs ?i = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw _ => rewrite H; f_equal; lia end ]
  end.
Local Ltac mlia := Z.to_euclidean_division_equations; lia.
Local Ltac brc :=
  rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_32_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap64_small by lia; rewrite ?OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymAux.szwrap32_small by lia;
  rewrite ?Z.mod_small by lia; lia.
Local Ltac fr_weak Hfr :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; apply Hfr; eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity.
Local Ltac clear_layout :=
  clear Hzin Hzain Hzout Hzaout Hzst Hsc Hcodes Hcodes_b Hwin Hwin_b Hinp Hinp_b Hout Hout_b Hrod
        Hd_spZ Hd_spS Hd_spI Hd_spP Hd_spW Hd_PZ Hd_PS Hd_PI Hd_PW Hd_ZS Hd_ZI Hd_ZW Hd_SI Hd_SW
        Hmap_sp Hmap_P Hmap_Z Hmap_S.
Local Ltac guards :=
  lazymatch goal with
  | |- @ex _ _ => idtac
  | |- _ => first [brc | mlia | progress (rewrite ?Z.lxor_m1_r; unfold Z.lnot); mlia | idtac]
  end.
Local Ltac kra_destr HK :=
  destruct HK as (K2 & K20 & K12 & K22 & K18 & K16 & K17 & K27 & K31 & K21 & K23 & K1 & K8 & K9).
(* the shadow facts on the memory m of a block (IfShA.memi_shf) *)
Local Ltac shf SV m ob HM :=
  destruct (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.memi_shf _ _ _ _ _ _ _ _ _ _ _ _ _ SV m ob A HM) as (ShZ & ShS & ShI & ShP & ShW & ShL & ShD).

(* a code-table entry byte's shadow read (IfShA.ctab_sh0_rd), at whichever of the entry's 4 bytes the goal names *)
Local Ltac ct0fin := first [ assumption | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_lencode C) | exact (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.ifp_r_distcode C) | lia ].
Local Ltac ct0 cp i :=
  first [ solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S cp i 0); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S cp i 1); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S cp i 2); ct0fin]
        | solve [eapply (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfShA.ctab_sh0_rd OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs _ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.LFIX6a OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.IfSpec6a.DFIX6a S cp i 3); ct0fin] ].

Local Notation KRa := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_1.KREGSa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) LC DC).
Local Notation MEMIa := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.InffastCtxa.MEMINV OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs mem sp (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_len (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.ic_outbuf c)) ZP S P0).
(*                      (speed helper of          ,                      ): the ASan edition         's symex_open
   block (                ;          's Ifw1         ), word for word but the pattern heads mkst / zw and
   StepTac.vm_eval with their full paths (PropExec homonym rule). *)
Local Ltac symex_open segs C fuel dirs rds pins vbx decl pvals rvals F1 F2 ms R HR Hfr Hms :=
  symex_closed C; symex_closed dirs; symex_closed rds; symex_closed pins; symex_closed vbx;
  symex_closed decl;
  lazymatch ms with
  | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst ?regs ?pcw ?mem ?rom =>
    let pcz := lazymatch pcw with
               | OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw ?z => z | Z_to_bv 64 ?z => z
               | _ => OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.StepTac.vm_eval (bv_unsigned pcw) end in
    let nv := symex_len pvals in
    let sok := symex_decl2 segs C fuel dirs rds pins vbx decl nv pcz in
    let ss0 := constr:(entry_state pcz pins vbx nv sok) in
    let res := eval vm_compute in (run segs C fuel true dirs rds ss0 []) in
    lazymatch res with
    | (?ss1, ?scs) =>
      let scsr := eval vm_compute in (rev scs) in
      let EE := constr:(mkE regs (pvals ++ rvals) F1 F2) in
      let fbv := eval vm_compute in (c_fb C) in
      let Hsc := fresh "Hsc" in
      let Hpins := fresh "Hpins" in
      let Hvb := fresh "Hvb" in
      let Hfb := fresh "Hfb" in
      let Hsok := fresh "Hsok" in
      let Hinv := fresh "Hinv" in
      assert (Hsc : scs_denot segs mem EE scsr);
      [ idtac
      | let Hsc0 := fresh "Hsc0" in
        assert (Hsc0 : scs_denot segs mem EE scs)
          by (unfold scs_denot in Hsc |- *; apply Forall_of_rev; exact Hsc);
        clear Hsc; rename Hsc0 into Hsc;
        assert (Hpins : pins_ok EE regs pins);
        [ idtac
        | assert (Hvb : vb_goals EE vbx);
          [ idtac
          | assert (Hfb : fb_goals EE fbv);
            [ idtac
            | assert (Hsok : rg_goals segs mem EE sok);
              [ idtac
              | destruct (symex_sound segs C fuel dirs rds pins vbx sok regs pvals rvals F1 F2 pcz pcw mem rom
                          ss1 scs
                          ltac:(vm_compute; reflexivity)
                          ltac:(reflexivity)
                          ltac:(first [ reflexivity | apply bv_eq; vm_compute; reflexivity ])
                          Hsc Hpins Hvb Hfb Hsok)
                as (R & HR & Hfr & Hinv & Hms);
              clear Hsc Hpins Hvb Hfb Hsok;
              let ch := eval vm_compute in (changed (sr_pins pins sr_id) (s_regs ss1)) in
              change (changed (sr_pins pins sr_id) (s_regs ss1)) with ch in Hfr;
              cbn [s_regs s_pc s_log] in HR, Hms, Hinv;
              symex_cbn_in Hms; symex_pc_lit_in Hms
            ] ] ] ] ]
    end
  end.
Local Ltac ob_sc :=
  unfold scs_denot;
  repeat first [ apply Forall_nil | apply Forall_cons ];
  symex_cbn; symex_auto.
Local Ltac ob_pins :=
  cbn [pins_ok];
  repeat match goal with
         | |- context [reg_of_nat (Z.to_nat ?z)] =>
             let n := eval vm_compute in (reg_of_nat (Z.to_nat z)) in
             change (reg_of_nat (Z.to_nat z)) with n
         end;
  symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_vb :=
  cbn [vb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I; symex_auto.
Local Ltac ob_fb :=
  cbn [fb_goals]; symex_cbn;
  repeat match goal with |- _ /\ _ => split end; try exact I;
  try (intros; symex_cbn; solve [auto | split; auto | lia]); symex_auto.
Local Ltac ob_sok_a :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I.
Local Ltac ob_sok_b :=
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sok :=
  cbn [rg_goals];
  repeat match goal with |- rg_goal _ _ _ _ /\ _ => split end; try exact I;
  unfold rg_goal; cbn [fst snd]; symex_cbn;
  repeat match goal with
         | |- context [Z.to_nat ?e] =>
             let n := eval vm_compute in (Z.to_nat e) in change (Z.to_nat e) with n
         end;
  try (split; [lia|]); try (split; [lia|]); symex_auto.
Local Ltac ob_sc_a := unfold scs_denot; repeat first [ apply Forall_nil | apply Forall_cons ].
Local Ltac ob_sc_b := symex_cbn; symex_auto.

Local Notation KC := (@OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.J6A.If6a_3.KCa sp ZP S I0 P0 X (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_lenbits s) LC DC).
Local Ltac kca_destr HK := destruct HK as (K2 & K20 & K12 & K22 & K18 & K16 & K17 & K27 & K31 & K21 & K23 & K1 & K8 & K9).

Local Ltac kdirs E := lazymatch type of E with _ = 0 => constr:([false]) | _ => constr:([true; true]) end.
Local Ltac slow1 x k E Ha := first [ pose proof (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.ShadowSym.addr_slow1 x k ltac:(lia) Ha E) | pose proof I ].
Local Ltac post_bnd := first [ lia | rewrite ?Z.mod_small by lia; lia | mlia ].
Local Ltac frs Hr := first [ reflexivity | eapply OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in_sub; [| exact Hr]; reflexivity ].
Local Ltac fr_chain2 Hfr2 Hfr1 :=
  let r := fresh "r" in let Hr := fresh "Hr" in
  intros r Hr; rewrite (Hfr2 r), (Hfr1 r); frs Hr.

(** The both wrapped window copy (op > wnext): L127276 .. L127324 (the head and the leg from the window's end) and
    L127630 .. L127668 (the middle, the leg from the window's start, the two ends). Registers: op in t3, len in a5,
    out in s3; `wsize + wnext`, the window's base and wnext come from frame cells 0, 32, 144. The head and the
    middle subtract their counts from len themselves (L127291, L127632); the ASan code did both in the ends. *)

(** W2h: +0x71c .. +0x768 (op - wnext < len) / +0xaf0: from = window + wsize + wnext - op (two trap checks: L127282
    no wrap; L127283 .. L127287 null kept), count = op - wnext (into t1) *)

  (** per-case cut (                      , from                      ): one case of wtrip2aA_h as a Section lemma, its
      statement the full context and goal printed at the cut (Section names left out), so wtrip2aA_h's Qed does not re-check it *)
  Lemma wtrip2aA_c1 :
    forall (SV : list (prod (prod Z nat) Z)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (ob : arr),
    forall (w i k : Z),
    forall (regs : bvmap 5 (bv 64)),
    forall (K2 : eq (getr regs 2) (zw sp)),
    forall (K20 : eq (getr regs 20) (zw 2147450880)),
    forall (K12 : eq (getr regs 12) (zw ZP)),
    forall (K22 : eq (getr regs 22) (zw S)),
    forall (K18 : eq (getr regs 18) (zw (Z.add I0 (x_last (J6S.InffastCtx.ffx_of s c r))))),
    forall (K16 : eq (getr regs 16) (zw (Z.add P0 (x_end (J6S.InffastCtx.ffx_of s c r))))),
    forall (K17 : eq (getr regs 17) (zw (codeptr_addr LFIX6a DFIX6a S (is_lencode s)))),
    forall (K27 : eq (getr regs 27) (zw (codeptr_addr LFIX6a DFIX6a S (is_distcode s)))),
    forall (K31 : eq (getr regs 31) (zw (-1))),
    forall (K21 : eq (getr regs 21) (zw 2)),
    forall (K23 : eq (getr regs 23) (zw 63)),
    forall (K1 : eq (getr regs 1) (zw 31)),
    forall (K8 : eq (getr regs 8) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (-1)))),
    forall (K9 : eq (getr regs 9) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) (-1)))),
    forall (HM : MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0 SV m ob),
    forall (H144 : In (pair (pair 144 8%nat) (is_wnext s)) SV),
    forall (H24 : eq (getr regs 24) (zw (Z.add WB w))),
    forall (H7 : eq (getr regs 7) (zw (Z.add WB w))),
    forall (H10 : eq (getr regs 10) (zw (Z.add P0 i))),
    forall (H19 : eq (getr regs 19) (zw (Z.add P0 i))),
    forall (H28 : eq (getr regs 28) (zw (Z.add (Z.add P0 i) 1))),
    forall (H6 : eq (getr regs 6) (zw k)),
    forall (Hk : and (Z.le 1 k) (Z.lt k (Z.pow 2 17))),
    forall (Hw : and (Z.le 0 w) (Z.lt w (arr_len (is_window s)))),
    forall (Hi : and (Z.le 0 i) (Z.lt i (arr_len (ic_outbuf c)))),
    forall (S144 : eq (rdn s6a_segs m (zw (Z.add sp 144)) 8) (Some (Z_to_le_bytes 8 (is_wnext s)))),
    forall (Hwin_m : cells s6a_segs m WB 1 1 (arr_len (is_window s)) (arr_get (is_window s))),
    forall (Hwb : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (arr_len (is_window s)))), and (Z.le 0 (arr_get (is_window s) i)) (Z.lt (arr_get (is_window s) i) 256)),
    forall (WP : forall (x : bv 64) (_ : and (Z.le P0 (bv_unsigned x)) (Z.lt (bv_unsigned x) (Z.add P0 (arr_len (ic_outbuf c))))), not (eq (m x) None)),
    forall (HdPW : sep P0 (arr_len (ic_outbuf c)) WB (arr_len (is_window s))),
    forall (HdspP : or (Z.le (Z.add sp 272) P0) (Z.le (Z.add P0 (arr_len (ic_outbuf c))) sp)),
    forall (Hv0 : Z.le 0 (arr_get (is_window s) w)),
    forall (Hv1 : Z.lt (arr_get (is_window s) w) 256),
    forall (HWB : Z.lt 0 WB),
    forall (HK' : KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) regs),
    forall (HZb : Z.le (Z.add ZP 112) (Z.pow 2 60)),
    forall (HSb : Z.le (Z.add S 7176) (Z.pow 2 60)),
    forall (HIb : Z.le (Z.add I0 (arr_len (ic_input c))) (Z.pow 2 60)),
    forall (HPb : Z.le (Z.add P0 (arr_len (ic_outbuf c))) (Z.pow 2 60)),
    forall (HWb : Z.le (Z.add WB (arr_len (is_window s))) (Z.pow 2 60)),
    forall (ShZ : shz0 s6a_segs m ZP 112),
    forall (ShS : shz0 s6a_segs m S 7176),
    forall (ShI : forall _ : Z.lt 0 (arr_len (ic_input c)), shz s6a_segs m I0 (arr_len (ic_input c))),
    forall (ShP : shz s6a_segs m P0 (arr_len (ic_outbuf c))),
    forall (ShW : shz s6a_segs m WB (arr_len (is_window s))),
    forall (ShL : shz0 s6a_segs m LFIX6a 2048),
    forall (ShD : shz0 s6a_segs m DFIX6a 128),
    forall (k1 : Z),
    forall (Hk1 : and (Z.le 0 k1) (Z.lt k1 8)),
    forall (Ha1 : addr_ok (Z.add WB w) k1),
    forall (RK1 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add WB w) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k1))),
    forall (k2 : Z),
    forall (Hk2 : and (Z.le 0 k2) (Z.lt k2 8)),
    forall (Ha2 : addr_ok (Z.add P0 i) k2),
    forall (RK2 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add P0 i) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k2))),
    forall (Kk1 : eq k 1),
    forall (E1 : eq k1 0),
    forall (E2 : eq k2 0),
    forall (H H0 : True),
    ex (fun R : bvmap 5 (bv 64) => and (msteps s6a_segs (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xca8)) : word) (wbytes m (zw (Z.add P0 i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6a_rom)) (and (KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) R) (and (eq (getr R 24) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 7) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 19) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 28) (zw (Z.add (Z.add (Z.add P0 i) 1) 1))) (and (eq (getr R 6) (zw (Z.sub k 1))) (and (eq (getr R 5) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 29) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : not (eq k 1), eq (getr R 10) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : eq k 1, eq (getr R 10) (zw (is_wnext s))) (forall (q : bv 5) (_ : eq (reg_in q (cons 5%bv (cons 6%bv (cons 7%bv (cons 10%bv (cons 11%bv (cons 14%bv (cons 19%bv (cons 24%bv (cons 28%bv (cons 29%bv nil))))))))))) false), eq (getr R q) (getr regs q))))))))))))).
  Proof using HON HP0 HS0 HW0 HZP0 Hbits0 Hdistbits0 Hlenbits0 Hsp0 Hsp1 Hwnext0 Hwnext1.
    intros SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0.
    clear_layout.
    1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    let rds := lazymatch type of Kk1 with
               | _ = 1 => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)])
               | _ => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]) end in
    symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) rds
      [(24, EAdd (EVar 32%nat) (EVar 33%nat)); (7, EAdd (EVar 32%nat) (EVar 33%nat)); (10, EAdd (EVar 34%nat) (EVar 35%nat));
       (19, EAdd (EVar 34%nat) (EVar 35%nat)); (28, EAdd (EAdd (EVar 34%nat) (EVar 35%nat)) (ELit 1)); (6, EVar 36%nat);
       (2, EVar 41%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256);
       (40%nat, 2^31); (41%nat, 2^63)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w; is_wnext s; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) R HR Hfr Hms).
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  3: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  2: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  1: first [ solve [guards] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "WTRIP2A-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: repeat lazymatch goal with
         | |- getr _ ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
         end.
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; f_equal; lia]|].
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; reflexivity]|].
  all: fr_weak Hfr.
  Qed.

  (** per-case cut (                      , from                      ): one case of wtrip2aA_h as a Section lemma, its
      statement the full context and goal printed at the cut (Section names left out), so wtrip2aA_h's Qed does not re-check it *)
  Lemma wtrip2aA_c2 :
    forall (SV : list (prod (prod Z nat) Z)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (ob : arr),
    forall (w i k : Z),
    forall (regs : bvmap 5 (bv 64)),
    forall (K2 : eq (getr regs 2) (zw sp)),
    forall (K20 : eq (getr regs 20) (zw 2147450880)),
    forall (K12 : eq (getr regs 12) (zw ZP)),
    forall (K22 : eq (getr regs 22) (zw S)),
    forall (K18 : eq (getr regs 18) (zw (Z.add I0 (x_last (J6S.InffastCtx.ffx_of s c r))))),
    forall (K16 : eq (getr regs 16) (zw (Z.add P0 (x_end (J6S.InffastCtx.ffx_of s c r))))),
    forall (K17 : eq (getr regs 17) (zw (codeptr_addr LFIX6a DFIX6a S (is_lencode s)))),
    forall (K27 : eq (getr regs 27) (zw (codeptr_addr LFIX6a DFIX6a S (is_distcode s)))),
    forall (K31 : eq (getr regs 31) (zw (-1))),
    forall (K21 : eq (getr regs 21) (zw 2)),
    forall (K23 : eq (getr regs 23) (zw 63)),
    forall (K1 : eq (getr regs 1) (zw 31)),
    forall (K8 : eq (getr regs 8) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (-1)))),
    forall (K9 : eq (getr regs 9) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) (-1)))),
    forall (HM : MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0 SV m ob),
    forall (H144 : In (pair (pair 144 8%nat) (is_wnext s)) SV),
    forall (H24 : eq (getr regs 24) (zw (Z.add WB w))),
    forall (H7 : eq (getr regs 7) (zw (Z.add WB w))),
    forall (H10 : eq (getr regs 10) (zw (Z.add P0 i))),
    forall (H19 : eq (getr regs 19) (zw (Z.add P0 i))),
    forall (H28 : eq (getr regs 28) (zw (Z.add (Z.add P0 i) 1))),
    forall (H6 : eq (getr regs 6) (zw k)),
    forall (Hk : and (Z.le 1 k) (Z.lt k (Z.pow 2 17))),
    forall (Hw : and (Z.le 0 w) (Z.lt w (arr_len (is_window s)))),
    forall (Hi : and (Z.le 0 i) (Z.lt i (arr_len (ic_outbuf c)))),
    forall (S144 : eq (rdn s6a_segs m (zw (Z.add sp 144)) 8) (Some (Z_to_le_bytes 8 (is_wnext s)))),
    forall (Hwin_m : cells s6a_segs m WB 1 1 (arr_len (is_window s)) (arr_get (is_window s))),
    forall (Hwb : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (arr_len (is_window s)))), and (Z.le 0 (arr_get (is_window s) i)) (Z.lt (arr_get (is_window s) i) 256)),
    forall (WP : forall (x : bv 64) (_ : and (Z.le P0 (bv_unsigned x)) (Z.lt (bv_unsigned x) (Z.add P0 (arr_len (ic_outbuf c))))), not (eq (m x) None)),
    forall (HdPW : sep P0 (arr_len (ic_outbuf c)) WB (arr_len (is_window s))),
    forall (HdspP : or (Z.le (Z.add sp 272) P0) (Z.le (Z.add P0 (arr_len (ic_outbuf c))) sp)),
    forall (Hv0 : Z.le 0 (arr_get (is_window s) w)),
    forall (Hv1 : Z.lt (arr_get (is_window s) w) 256),
    forall (HWB : Z.lt 0 WB),
    forall (HK' : KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) regs),
    forall (HZb : Z.le (Z.add ZP 112) (Z.pow 2 60)),
    forall (HSb : Z.le (Z.add S 7176) (Z.pow 2 60)),
    forall (HIb : Z.le (Z.add I0 (arr_len (ic_input c))) (Z.pow 2 60)),
    forall (HPb : Z.le (Z.add P0 (arr_len (ic_outbuf c))) (Z.pow 2 60)),
    forall (HWb : Z.le (Z.add WB (arr_len (is_window s))) (Z.pow 2 60)),
    forall (ShZ : shz0 s6a_segs m ZP 112),
    forall (ShS : shz0 s6a_segs m S 7176),
    forall (ShI : forall _ : Z.lt 0 (arr_len (ic_input c)), shz s6a_segs m I0 (arr_len (ic_input c))),
    forall (ShP : shz s6a_segs m P0 (arr_len (ic_outbuf c))),
    forall (ShW : shz s6a_segs m WB (arr_len (is_window s))),
    forall (ShL : shz0 s6a_segs m LFIX6a 2048),
    forall (ShD : shz0 s6a_segs m DFIX6a 128),
    forall (k1 : Z),
    forall (Hk1 : and (Z.le 0 k1) (Z.lt k1 8)),
    forall (Ha1 : addr_ok (Z.add WB w) k1),
    forall (RK1 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add WB w) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k1))),
    forall (k2 : Z),
    forall (Hk2 : and (Z.le 0 k2) (Z.lt k2 8)),
    forall (Ha2 : addr_ok (Z.add P0 i) k2),
    forall (RK2 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add P0 i) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k2))),
    forall (Kk1 : eq k 1),
    forall (E1 : eq k1 0),
    forall (E2 : not (eq k2 0)),
    forall (H : True),
    forall (H0 : and (Z.lt (Z.modulo (Z.add P0 i) (Z.pow 2 3)) k2) (Z.lt (Z.land (Z.add P0 i) 7) k2)),
    ex (fun R : bvmap 5 (bv 64) => and (msteps s6a_segs (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xca8)) : word) (wbytes m (zw (Z.add P0 i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6a_rom)) (and (KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) R) (and (eq (getr R 24) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 7) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 19) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 28) (zw (Z.add (Z.add (Z.add P0 i) 1) 1))) (and (eq (getr R 6) (zw (Z.sub k 1))) (and (eq (getr R 5) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 29) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : not (eq k 1), eq (getr R 10) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : eq k 1, eq (getr R 10) (zw (is_wnext s))) (forall (q : bv 5) (_ : eq (reg_in q (cons 5%bv (cons 6%bv (cons 7%bv (cons 10%bv (cons 11%bv (cons 14%bv (cons 19%bv (cons 24%bv (cons 28%bv (cons 29%bv nil))))))))))) false), eq (getr R q) (getr regs q))))))))))))).
  Proof using HON HP0 HS0 HW0 HZP0 Hbits0 Hdistbits0 Hlenbits0 Hsp0 Hsp1 Hwnext0 Hwnext1.
    intros SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0.
    clear_layout.
    1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    let rds := lazymatch type of Kk1 with
               | _ = 1 => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)])
               | _ => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]) end in
    symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) rds
      [(24, EAdd (EVar 32%nat) (EVar 33%nat)); (7, EAdd (EVar 32%nat) (EVar 33%nat)); (10, EAdd (EVar 34%nat) (EVar 35%nat));
       (19, EAdd (EVar 34%nat) (EVar 35%nat)); (28, EAdd (EAdd (EVar 34%nat) (EVar 35%nat)) (ELit 1)); (6, EVar 36%nat);
       (2, EVar 41%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256);
       (40%nat, 2^31); (41%nat, 2^63)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w; is_wnext s; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) R HR Hfr Hms).
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  3: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  2: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  1: first [ solve [guards] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "WTRIP2A-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: repeat lazymatch goal with
         | |- getr _ ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
         end.
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; f_equal; lia]|].
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; reflexivity]|].
  all: fr_weak Hfr.
  Qed.

  (** per-case cut (                      , from                      ): one case of wtrip2aA_h as a Section lemma, its
      statement the full context and goal printed at the cut (Section names left out), so wtrip2aA_h's Qed does not re-check it *)
  Lemma wtrip2aA_c3 :
    forall (SV : list (prod (prod Z nat) Z)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (ob : arr),
    forall (w i k : Z),
    forall (regs : bvmap 5 (bv 64)),
    forall (K2 : eq (getr regs 2) (zw sp)),
    forall (K20 : eq (getr regs 20) (zw 2147450880)),
    forall (K12 : eq (getr regs 12) (zw ZP)),
    forall (K22 : eq (getr regs 22) (zw S)),
    forall (K18 : eq (getr regs 18) (zw (Z.add I0 (x_last (J6S.InffastCtx.ffx_of s c r))))),
    forall (K16 : eq (getr regs 16) (zw (Z.add P0 (x_end (J6S.InffastCtx.ffx_of s c r))))),
    forall (K17 : eq (getr regs 17) (zw (codeptr_addr LFIX6a DFIX6a S (is_lencode s)))),
    forall (K27 : eq (getr regs 27) (zw (codeptr_addr LFIX6a DFIX6a S (is_distcode s)))),
    forall (K31 : eq (getr regs 31) (zw (-1))),
    forall (K21 : eq (getr regs 21) (zw 2)),
    forall (K23 : eq (getr regs 23) (zw 63)),
    forall (K1 : eq (getr regs 1) (zw 31)),
    forall (K8 : eq (getr regs 8) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (-1)))),
    forall (K9 : eq (getr regs 9) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) (-1)))),
    forall (HM : MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0 SV m ob),
    forall (H144 : In (pair (pair 144 8%nat) (is_wnext s)) SV),
    forall (H24 : eq (getr regs 24) (zw (Z.add WB w))),
    forall (H7 : eq (getr regs 7) (zw (Z.add WB w))),
    forall (H10 : eq (getr regs 10) (zw (Z.add P0 i))),
    forall (H19 : eq (getr regs 19) (zw (Z.add P0 i))),
    forall (H28 : eq (getr regs 28) (zw (Z.add (Z.add P0 i) 1))),
    forall (H6 : eq (getr regs 6) (zw k)),
    forall (Hk : and (Z.le 1 k) (Z.lt k (Z.pow 2 17))),
    forall (Hw : and (Z.le 0 w) (Z.lt w (arr_len (is_window s)))),
    forall (Hi : and (Z.le 0 i) (Z.lt i (arr_len (ic_outbuf c)))),
    forall (S144 : eq (rdn s6a_segs m (zw (Z.add sp 144)) 8) (Some (Z_to_le_bytes 8 (is_wnext s)))),
    forall (Hwin_m : cells s6a_segs m WB 1 1 (arr_len (is_window s)) (arr_get (is_window s))),
    forall (Hwb : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (arr_len (is_window s)))), and (Z.le 0 (arr_get (is_window s) i)) (Z.lt (arr_get (is_window s) i) 256)),
    forall (WP : forall (x : bv 64) (_ : and (Z.le P0 (bv_unsigned x)) (Z.lt (bv_unsigned x) (Z.add P0 (arr_len (ic_outbuf c))))), not (eq (m x) None)),
    forall (HdPW : sep P0 (arr_len (ic_outbuf c)) WB (arr_len (is_window s))),
    forall (HdspP : or (Z.le (Z.add sp 272) P0) (Z.le (Z.add P0 (arr_len (ic_outbuf c))) sp)),
    forall (Hv0 : Z.le 0 (arr_get (is_window s) w)),
    forall (Hv1 : Z.lt (arr_get (is_window s) w) 256),
    forall (HWB : Z.lt 0 WB),
    forall (HK' : KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) regs),
    forall (HZb : Z.le (Z.add ZP 112) (Z.pow 2 60)),
    forall (HSb : Z.le (Z.add S 7176) (Z.pow 2 60)),
    forall (HIb : Z.le (Z.add I0 (arr_len (ic_input c))) (Z.pow 2 60)),
    forall (HPb : Z.le (Z.add P0 (arr_len (ic_outbuf c))) (Z.pow 2 60)),
    forall (HWb : Z.le (Z.add WB (arr_len (is_window s))) (Z.pow 2 60)),
    forall (ShZ : shz0 s6a_segs m ZP 112),
    forall (ShS : shz0 s6a_segs m S 7176),
    forall (ShI : forall _ : Z.lt 0 (arr_len (ic_input c)), shz s6a_segs m I0 (arr_len (ic_input c))),
    forall (ShP : shz s6a_segs m P0 (arr_len (ic_outbuf c))),
    forall (ShW : shz s6a_segs m WB (arr_len (is_window s))),
    forall (ShL : shz0 s6a_segs m LFIX6a 2048),
    forall (ShD : shz0 s6a_segs m DFIX6a 128),
    forall (k1 : Z),
    forall (Hk1 : and (Z.le 0 k1) (Z.lt k1 8)),
    forall (Ha1 : addr_ok (Z.add WB w) k1),
    forall (RK1 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add WB w) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k1))),
    forall (k2 : Z),
    forall (Hk2 : and (Z.le 0 k2) (Z.lt k2 8)),
    forall (Ha2 : addr_ok (Z.add P0 i) k2),
    forall (RK2 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add P0 i) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k2))),
    forall (Kk1 : eq k 1),
    forall (E1 : not (eq k1 0)),
    forall (E2 : eq k2 0),
    forall (H : and (Z.lt (Z.modulo (Z.add WB w) (Z.pow 2 3)) k1) (Z.lt (Z.land (Z.add WB w) 7) k1)),
    forall (H0 : True),
    ex (fun R : bvmap 5 (bv 64) => and (msteps s6a_segs (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xca8)) : word) (wbytes m (zw (Z.add P0 i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6a_rom)) (and (KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) R) (and (eq (getr R 24) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 7) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 19) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 28) (zw (Z.add (Z.add (Z.add P0 i) 1) 1))) (and (eq (getr R 6) (zw (Z.sub k 1))) (and (eq (getr R 5) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 29) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : not (eq k 1), eq (getr R 10) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : eq k 1, eq (getr R 10) (zw (is_wnext s))) (forall (q : bv 5) (_ : eq (reg_in q (cons 5%bv (cons 6%bv (cons 7%bv (cons 10%bv (cons 11%bv (cons 14%bv (cons 19%bv (cons 24%bv (cons 28%bv (cons 29%bv nil))))))))))) false), eq (getr R q) (getr regs q))))))))))))).
  Proof using HON HP0 HS0 HW0 HZP0 Hbits0 Hdistbits0 Hlenbits0 Hsp0 Hsp1 Hwnext0 Hwnext1.
    intros SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0.
    clear_layout.
    1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    let rds := lazymatch type of Kk1 with
               | _ = 1 => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)])
               | _ => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]) end in
    symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) rds
      [(24, EAdd (EVar 32%nat) (EVar 33%nat)); (7, EAdd (EVar 32%nat) (EVar 33%nat)); (10, EAdd (EVar 34%nat) (EVar 35%nat));
       (19, EAdd (EVar 34%nat) (EVar 35%nat)); (28, EAdd (EAdd (EVar 34%nat) (EVar 35%nat)) (ELit 1)); (6, EVar 36%nat);
       (2, EVar 41%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256);
       (40%nat, 2^31); (41%nat, 2^63)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w; is_wnext s; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) R HR Hfr Hms).
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  3: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  2: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  1: first [ solve [guards] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "WTRIP2A-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: repeat lazymatch goal with
         | |- getr _ ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
         end.
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; f_equal; lia]|].
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; reflexivity]|].
  all: fr_weak Hfr.
  Qed.

  (** per-case cut (                      , from                      ): one case of wtrip2aA_h as a Section lemma, its
      statement the full context and goal printed at the cut (Section names left out), so wtrip2aA_h's Qed does not re-check it *)
  Lemma wtrip2aA_c4 :
    forall (SV : list (prod (prod Z nat) Z)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (ob : arr),
    forall (w i k : Z),
    forall (regs : bvmap 5 (bv 64)),
    forall (K2 : eq (getr regs 2) (zw sp)),
    forall (K20 : eq (getr regs 20) (zw 2147450880)),
    forall (K12 : eq (getr regs 12) (zw ZP)),
    forall (K22 : eq (getr regs 22) (zw S)),
    forall (K18 : eq (getr regs 18) (zw (Z.add I0 (x_last (J6S.InffastCtx.ffx_of s c r))))),
    forall (K16 : eq (getr regs 16) (zw (Z.add P0 (x_end (J6S.InffastCtx.ffx_of s c r))))),
    forall (K17 : eq (getr regs 17) (zw (codeptr_addr LFIX6a DFIX6a S (is_lencode s)))),
    forall (K27 : eq (getr regs 27) (zw (codeptr_addr LFIX6a DFIX6a S (is_distcode s)))),
    forall (K31 : eq (getr regs 31) (zw (-1))),
    forall (K21 : eq (getr regs 21) (zw 2)),
    forall (K23 : eq (getr regs 23) (zw 63)),
    forall (K1 : eq (getr regs 1) (zw 31)),
    forall (K8 : eq (getr regs 8) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (-1)))),
    forall (K9 : eq (getr regs 9) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) (-1)))),
    forall (HM : MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0 SV m ob),
    forall (H144 : In (pair (pair 144 8%nat) (is_wnext s)) SV),
    forall (H24 : eq (getr regs 24) (zw (Z.add WB w))),
    forall (H7 : eq (getr regs 7) (zw (Z.add WB w))),
    forall (H10 : eq (getr regs 10) (zw (Z.add P0 i))),
    forall (H19 : eq (getr regs 19) (zw (Z.add P0 i))),
    forall (H28 : eq (getr regs 28) (zw (Z.add (Z.add P0 i) 1))),
    forall (H6 : eq (getr regs 6) (zw k)),
    forall (Hk : and (Z.le 1 k) (Z.lt k (Z.pow 2 17))),
    forall (Hw : and (Z.le 0 w) (Z.lt w (arr_len (is_window s)))),
    forall (Hi : and (Z.le 0 i) (Z.lt i (arr_len (ic_outbuf c)))),
    forall (S144 : eq (rdn s6a_segs m (zw (Z.add sp 144)) 8) (Some (Z_to_le_bytes 8 (is_wnext s)))),
    forall (Hwin_m : cells s6a_segs m WB 1 1 (arr_len (is_window s)) (arr_get (is_window s))),
    forall (Hwb : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (arr_len (is_window s)))), and (Z.le 0 (arr_get (is_window s) i)) (Z.lt (arr_get (is_window s) i) 256)),
    forall (WP : forall (x : bv 64) (_ : and (Z.le P0 (bv_unsigned x)) (Z.lt (bv_unsigned x) (Z.add P0 (arr_len (ic_outbuf c))))), not (eq (m x) None)),
    forall (HdPW : sep P0 (arr_len (ic_outbuf c)) WB (arr_len (is_window s))),
    forall (HdspP : or (Z.le (Z.add sp 272) P0) (Z.le (Z.add P0 (arr_len (ic_outbuf c))) sp)),
    forall (Hv0 : Z.le 0 (arr_get (is_window s) w)),
    forall (Hv1 : Z.lt (arr_get (is_window s) w) 256),
    forall (HWB : Z.lt 0 WB),
    forall (HK' : KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) regs),
    forall (HZb : Z.le (Z.add ZP 112) (Z.pow 2 60)),
    forall (HSb : Z.le (Z.add S 7176) (Z.pow 2 60)),
    forall (HIb : Z.le (Z.add I0 (arr_len (ic_input c))) (Z.pow 2 60)),
    forall (HPb : Z.le (Z.add P0 (arr_len (ic_outbuf c))) (Z.pow 2 60)),
    forall (HWb : Z.le (Z.add WB (arr_len (is_window s))) (Z.pow 2 60)),
    forall (ShZ : shz0 s6a_segs m ZP 112),
    forall (ShS : shz0 s6a_segs m S 7176),
    forall (ShI : forall _ : Z.lt 0 (arr_len (ic_input c)), shz s6a_segs m I0 (arr_len (ic_input c))),
    forall (ShP : shz s6a_segs m P0 (arr_len (ic_outbuf c))),
    forall (ShW : shz s6a_segs m WB (arr_len (is_window s))),
    forall (ShL : shz0 s6a_segs m LFIX6a 2048),
    forall (ShD : shz0 s6a_segs m DFIX6a 128),
    forall (k1 : Z),
    forall (Hk1 : and (Z.le 0 k1) (Z.lt k1 8)),
    forall (Ha1 : addr_ok (Z.add WB w) k1),
    forall (RK1 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add WB w) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k1))),
    forall (k2 : Z),
    forall (Hk2 : and (Z.le 0 k2) (Z.lt k2 8)),
    forall (Ha2 : addr_ok (Z.add P0 i) k2),
    forall (RK2 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add P0 i) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k2))),
    forall (Kk1 : eq k 1),
    forall (E1 : not (eq k1 0)),
    forall (E2 : not (eq k2 0)),
    forall (H : and (Z.lt (Z.modulo (Z.add WB w) (Z.pow 2 3)) k1) (Z.lt (Z.land (Z.add WB w) 7) k1)),
    forall (H0 : and (Z.lt (Z.modulo (Z.add P0 i) (Z.pow 2 3)) k2) (Z.lt (Z.land (Z.add P0 i) 7) k2)),
    ex (fun R : bvmap 5 (bv 64) => and (msteps s6a_segs (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xca8)) : word) (wbytes m (zw (Z.add P0 i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6a_rom)) (and (KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) R) (and (eq (getr R 24) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 7) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 19) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 28) (zw (Z.add (Z.add (Z.add P0 i) 1) 1))) (and (eq (getr R 6) (zw (Z.sub k 1))) (and (eq (getr R 5) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 29) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : not (eq k 1), eq (getr R 10) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : eq k 1, eq (getr R 10) (zw (is_wnext s))) (forall (q : bv 5) (_ : eq (reg_in q (cons 5%bv (cons 6%bv (cons 7%bv (cons 10%bv (cons 11%bv (cons 14%bv (cons 19%bv (cons 24%bv (cons 28%bv (cons 29%bv nil))))))))))) false), eq (getr R q) (getr regs q))))))))))))).
  Proof using HON HP0 HS0 HW0 HZP0 Hbits0 Hdistbits0 Hlenbits0 Hsp0 Hsp1 Hwnext0 Hwnext1.
    intros SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0.
    clear_layout.
    1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    let rds := lazymatch type of Kk1 with
               | _ = 1 => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)])
               | _ => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]) end in
    symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) rds
      [(24, EAdd (EVar 32%nat) (EVar 33%nat)); (7, EAdd (EVar 32%nat) (EVar 33%nat)); (10, EAdd (EVar 34%nat) (EVar 35%nat));
       (19, EAdd (EVar 34%nat) (EVar 35%nat)); (28, EAdd (EAdd (EVar 34%nat) (EVar 35%nat)) (ELit 1)); (6, EVar 36%nat);
       (2, EVar 41%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256);
       (40%nat, 2^31); (41%nat, 2^63)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w; is_wnext s; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) R HR Hfr Hms).
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  3: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  2: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  1: first [ solve [guards] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "WTRIP2A-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: repeat lazymatch goal with
         | |- getr _ ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
         end.
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; f_equal; lia]|].
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; reflexivity]|].
  all: fr_weak Hfr.
  Qed.

  (** per-case cut (                      , from                      ): one case of wtrip2aA_h as a Section lemma, its
      statement the full context and goal printed at the cut (Section names left out), so wtrip2aA_h's Qed does not re-check it *)
  Lemma wtrip2aA_c5 :
    forall (SV : list (prod (prod Z nat) Z)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (ob : arr),
    forall (w i k : Z),
    forall (regs : bvmap 5 (bv 64)),
    forall (K2 : eq (getr regs 2) (zw sp)),
    forall (K20 : eq (getr regs 20) (zw 2147450880)),
    forall (K12 : eq (getr regs 12) (zw ZP)),
    forall (K22 : eq (getr regs 22) (zw S)),
    forall (K18 : eq (getr regs 18) (zw (Z.add I0 (x_last (J6S.InffastCtx.ffx_of s c r))))),
    forall (K16 : eq (getr regs 16) (zw (Z.add P0 (x_end (J6S.InffastCtx.ffx_of s c r))))),
    forall (K17 : eq (getr regs 17) (zw (codeptr_addr LFIX6a DFIX6a S (is_lencode s)))),
    forall (K27 : eq (getr regs 27) (zw (codeptr_addr LFIX6a DFIX6a S (is_distcode s)))),
    forall (K31 : eq (getr regs 31) (zw (-1))),
    forall (K21 : eq (getr regs 21) (zw 2)),
    forall (K23 : eq (getr regs 23) (zw 63)),
    forall (K1 : eq (getr regs 1) (zw 31)),
    forall (K8 : eq (getr regs 8) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (-1)))),
    forall (K9 : eq (getr regs 9) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) (-1)))),
    forall (HM : MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0 SV m ob),
    forall (H144 : In (pair (pair 144 8%nat) (is_wnext s)) SV),
    forall (H24 : eq (getr regs 24) (zw (Z.add WB w))),
    forall (H7 : eq (getr regs 7) (zw (Z.add WB w))),
    forall (H10 : eq (getr regs 10) (zw (Z.add P0 i))),
    forall (H19 : eq (getr regs 19) (zw (Z.add P0 i))),
    forall (H28 : eq (getr regs 28) (zw (Z.add (Z.add P0 i) 1))),
    forall (H6 : eq (getr regs 6) (zw k)),
    forall (Hk : and (Z.le 1 k) (Z.lt k (Z.pow 2 17))),
    forall (Hw : and (Z.le 0 w) (Z.lt w (arr_len (is_window s)))),
    forall (Hi : and (Z.le 0 i) (Z.lt i (arr_len (ic_outbuf c)))),
    forall (S144 : eq (rdn s6a_segs m (zw (Z.add sp 144)) 8) (Some (Z_to_le_bytes 8 (is_wnext s)))),
    forall (Hwin_m : cells s6a_segs m WB 1 1 (arr_len (is_window s)) (arr_get (is_window s))),
    forall (Hwb : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (arr_len (is_window s)))), and (Z.le 0 (arr_get (is_window s) i)) (Z.lt (arr_get (is_window s) i) 256)),
    forall (WP : forall (x : bv 64) (_ : and (Z.le P0 (bv_unsigned x)) (Z.lt (bv_unsigned x) (Z.add P0 (arr_len (ic_outbuf c))))), not (eq (m x) None)),
    forall (HdPW : sep P0 (arr_len (ic_outbuf c)) WB (arr_len (is_window s))),
    forall (HdspP : or (Z.le (Z.add sp 272) P0) (Z.le (Z.add P0 (arr_len (ic_outbuf c))) sp)),
    forall (Hv0 : Z.le 0 (arr_get (is_window s) w)),
    forall (Hv1 : Z.lt (arr_get (is_window s) w) 256),
    forall (HWB : Z.lt 0 WB),
    forall (HK' : KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) regs),
    forall (HZb : Z.le (Z.add ZP 112) (Z.pow 2 60)),
    forall (HSb : Z.le (Z.add S 7176) (Z.pow 2 60)),
    forall (HIb : Z.le (Z.add I0 (arr_len (ic_input c))) (Z.pow 2 60)),
    forall (HPb : Z.le (Z.add P0 (arr_len (ic_outbuf c))) (Z.pow 2 60)),
    forall (HWb : Z.le (Z.add WB (arr_len (is_window s))) (Z.pow 2 60)),
    forall (ShZ : shz0 s6a_segs m ZP 112),
    forall (ShS : shz0 s6a_segs m S 7176),
    forall (ShI : forall _ : Z.lt 0 (arr_len (ic_input c)), shz s6a_segs m I0 (arr_len (ic_input c))),
    forall (ShP : shz s6a_segs m P0 (arr_len (ic_outbuf c))),
    forall (ShW : shz s6a_segs m WB (arr_len (is_window s))),
    forall (ShL : shz0 s6a_segs m LFIX6a 2048),
    forall (ShD : shz0 s6a_segs m DFIX6a 128),
    forall (k1 : Z),
    forall (Hk1 : and (Z.le 0 k1) (Z.lt k1 8)),
    forall (Ha1 : addr_ok (Z.add WB w) k1),
    forall (RK1 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add WB w) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k1))),
    forall (k2 : Z),
    forall (Hk2 : and (Z.le 0 k2) (Z.lt k2 8)),
    forall (Ha2 : addr_ok (Z.add P0 i) k2),
    forall (RK2 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add P0 i) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k2))),
    forall (Kk1 : not (eq k 1)),
    forall (E1 : eq k1 0),
    forall (E2 : eq k2 0),
    forall (H H0 : True),
    ex (fun R : bvmap 5 (bv 64) => and (msteps s6a_segs (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word) (wbytes m (zw (Z.add P0 i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6a_rom)) (and (KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) R) (and (eq (getr R 24) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 7) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 19) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 28) (zw (Z.add (Z.add (Z.add P0 i) 1) 1))) (and (eq (getr R 6) (zw (Z.sub k 1))) (and (eq (getr R 5) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 29) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : not (eq k 1), eq (getr R 10) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : eq k 1, eq (getr R 10) (zw (is_wnext s))) (forall (q : bv 5) (_ : eq (reg_in q (cons 5%bv (cons 6%bv (cons 7%bv (cons 10%bv (cons 11%bv (cons 14%bv (cons 19%bv (cons 24%bv (cons 28%bv (cons 29%bv nil))))))))))) false), eq (getr R q) (getr regs q))))))))))))).
  Proof using HON HP0 HS0 HW0 HZP0 Hbits0 Hdistbits0 Hlenbits0 Hsp0 Hsp1 Hwnext0 Hwnext1.
    intros SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0.
    clear_layout.
    1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    let rds := lazymatch type of Kk1 with
               | _ = 1 => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)])
               | _ => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]) end in
    symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) rds
      [(24, EAdd (EVar 32%nat) (EVar 33%nat)); (7, EAdd (EVar 32%nat) (EVar 33%nat)); (10, EAdd (EVar 34%nat) (EVar 35%nat));
       (19, EAdd (EVar 34%nat) (EVar 35%nat)); (28, EAdd (EAdd (EVar 34%nat) (EVar 35%nat)) (ELit 1)); (6, EVar 36%nat);
       (2, EVar 41%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256);
       (40%nat, 2^31); (41%nat, 2^63)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w; is_wnext s; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) R HR Hfr Hms).
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  3: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  2: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  1: first [ solve [guards] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "WTRIP2A-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: repeat lazymatch goal with
         | |- getr _ ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
         end.
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; f_equal; lia]|].
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; reflexivity]|].
  all: fr_weak Hfr.
  Qed.

  (** per-case cut (                      , from                      ): one case of wtrip2aA_h as a Section lemma, its
      statement the full context and goal printed at the cut (Section names left out), so wtrip2aA_h's Qed does not re-check it *)
  Lemma wtrip2aA_c6 :
    forall (SV : list (prod (prod Z nat) Z)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (ob : arr),
    forall (w i k : Z),
    forall (regs : bvmap 5 (bv 64)),
    forall (K2 : eq (getr regs 2) (zw sp)),
    forall (K20 : eq (getr regs 20) (zw 2147450880)),
    forall (K12 : eq (getr regs 12) (zw ZP)),
    forall (K22 : eq (getr regs 22) (zw S)),
    forall (K18 : eq (getr regs 18) (zw (Z.add I0 (x_last (J6S.InffastCtx.ffx_of s c r))))),
    forall (K16 : eq (getr regs 16) (zw (Z.add P0 (x_end (J6S.InffastCtx.ffx_of s c r))))),
    forall (K17 : eq (getr regs 17) (zw (codeptr_addr LFIX6a DFIX6a S (is_lencode s)))),
    forall (K27 : eq (getr regs 27) (zw (codeptr_addr LFIX6a DFIX6a S (is_distcode s)))),
    forall (K31 : eq (getr regs 31) (zw (-1))),
    forall (K21 : eq (getr regs 21) (zw 2)),
    forall (K23 : eq (getr regs 23) (zw 63)),
    forall (K1 : eq (getr regs 1) (zw 31)),
    forall (K8 : eq (getr regs 8) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (-1)))),
    forall (K9 : eq (getr regs 9) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) (-1)))),
    forall (HM : MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0 SV m ob),
    forall (H144 : In (pair (pair 144 8%nat) (is_wnext s)) SV),
    forall (H24 : eq (getr regs 24) (zw (Z.add WB w))),
    forall (H7 : eq (getr regs 7) (zw (Z.add WB w))),
    forall (H10 : eq (getr regs 10) (zw (Z.add P0 i))),
    forall (H19 : eq (getr regs 19) (zw (Z.add P0 i))),
    forall (H28 : eq (getr regs 28) (zw (Z.add (Z.add P0 i) 1))),
    forall (H6 : eq (getr regs 6) (zw k)),
    forall (Hk : and (Z.le 1 k) (Z.lt k (Z.pow 2 17))),
    forall (Hw : and (Z.le 0 w) (Z.lt w (arr_len (is_window s)))),
    forall (Hi : and (Z.le 0 i) (Z.lt i (arr_len (ic_outbuf c)))),
    forall (S144 : eq (rdn s6a_segs m (zw (Z.add sp 144)) 8) (Some (Z_to_le_bytes 8 (is_wnext s)))),
    forall (Hwin_m : cells s6a_segs m WB 1 1 (arr_len (is_window s)) (arr_get (is_window s))),
    forall (Hwb : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (arr_len (is_window s)))), and (Z.le 0 (arr_get (is_window s) i)) (Z.lt (arr_get (is_window s) i) 256)),
    forall (WP : forall (x : bv 64) (_ : and (Z.le P0 (bv_unsigned x)) (Z.lt (bv_unsigned x) (Z.add P0 (arr_len (ic_outbuf c))))), not (eq (m x) None)),
    forall (HdPW : sep P0 (arr_len (ic_outbuf c)) WB (arr_len (is_window s))),
    forall (HdspP : or (Z.le (Z.add sp 272) P0) (Z.le (Z.add P0 (arr_len (ic_outbuf c))) sp)),
    forall (Hv0 : Z.le 0 (arr_get (is_window s) w)),
    forall (Hv1 : Z.lt (arr_get (is_window s) w) 256),
    forall (HWB : Z.lt 0 WB),
    forall (HK' : KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) regs),
    forall (HZb : Z.le (Z.add ZP 112) (Z.pow 2 60)),
    forall (HSb : Z.le (Z.add S 7176) (Z.pow 2 60)),
    forall (HIb : Z.le (Z.add I0 (arr_len (ic_input c))) (Z.pow 2 60)),
    forall (HPb : Z.le (Z.add P0 (arr_len (ic_outbuf c))) (Z.pow 2 60)),
    forall (HWb : Z.le (Z.add WB (arr_len (is_window s))) (Z.pow 2 60)),
    forall (ShZ : shz0 s6a_segs m ZP 112),
    forall (ShS : shz0 s6a_segs m S 7176),
    forall (ShI : forall _ : Z.lt 0 (arr_len (ic_input c)), shz s6a_segs m I0 (arr_len (ic_input c))),
    forall (ShP : shz s6a_segs m P0 (arr_len (ic_outbuf c))),
    forall (ShW : shz s6a_segs m WB (arr_len (is_window s))),
    forall (ShL : shz0 s6a_segs m LFIX6a 2048),
    forall (ShD : shz0 s6a_segs m DFIX6a 128),
    forall (k1 : Z),
    forall (Hk1 : and (Z.le 0 k1) (Z.lt k1 8)),
    forall (Ha1 : addr_ok (Z.add WB w) k1),
    forall (RK1 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add WB w) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k1))),
    forall (k2 : Z),
    forall (Hk2 : and (Z.le 0 k2) (Z.lt k2 8)),
    forall (Ha2 : addr_ok (Z.add P0 i) k2),
    forall (RK2 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add P0 i) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k2))),
    forall (Kk1 : not (eq k 1)),
    forall (E1 : eq k1 0),
    forall (E2 : not (eq k2 0)),
    forall (H : True),
    forall (H0 : and (Z.lt (Z.modulo (Z.add P0 i) (Z.pow 2 3)) k2) (Z.lt (Z.land (Z.add P0 i) 7) k2)),
    ex (fun R : bvmap 5 (bv 64) => and (msteps s6a_segs (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word) (wbytes m (zw (Z.add P0 i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6a_rom)) (and (KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) R) (and (eq (getr R 24) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 7) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 19) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 28) (zw (Z.add (Z.add (Z.add P0 i) 1) 1))) (and (eq (getr R 6) (zw (Z.sub k 1))) (and (eq (getr R 5) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 29) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : not (eq k 1), eq (getr R 10) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : eq k 1, eq (getr R 10) (zw (is_wnext s))) (forall (q : bv 5) (_ : eq (reg_in q (cons 5%bv (cons 6%bv (cons 7%bv (cons 10%bv (cons 11%bv (cons 14%bv (cons 19%bv (cons 24%bv (cons 28%bv (cons 29%bv nil))))))))))) false), eq (getr R q) (getr regs q))))))))))))).
  Proof using HON HP0 HS0 HW0 HZP0 Hbits0 Hdistbits0 Hlenbits0 Hsp0 Hsp1 Hwnext0 Hwnext1.
    intros SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0.
    clear_layout.
    1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    let rds := lazymatch type of Kk1 with
               | _ = 1 => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)])
               | _ => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]) end in
    symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) rds
      [(24, EAdd (EVar 32%nat) (EVar 33%nat)); (7, EAdd (EVar 32%nat) (EVar 33%nat)); (10, EAdd (EVar 34%nat) (EVar 35%nat));
       (19, EAdd (EVar 34%nat) (EVar 35%nat)); (28, EAdd (EAdd (EVar 34%nat) (EVar 35%nat)) (ELit 1)); (6, EVar 36%nat);
       (2, EVar 41%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256);
       (40%nat, 2^31); (41%nat, 2^63)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w; is_wnext s; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) R HR Hfr Hms).
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  3: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  2: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  1: first [ solve [guards] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "WTRIP2A-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: repeat lazymatch goal with
         | |- getr _ ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
         end.
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; f_equal; lia]|].
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; reflexivity]|].
  all: fr_weak Hfr.
  Qed.

  (** per-case cut (                      , from                      ): one case of wtrip2aA_h as a Section lemma, its
      statement the full context and goal printed at the cut (Section names left out), so wtrip2aA_h's Qed does not re-check it *)
  Lemma wtrip2aA_c7 :
    forall (SV : list (prod (prod Z nat) Z)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (ob : arr),
    forall (w i k : Z),
    forall (regs : bvmap 5 (bv 64)),
    forall (K2 : eq (getr regs 2) (zw sp)),
    forall (K20 : eq (getr regs 20) (zw 2147450880)),
    forall (K12 : eq (getr regs 12) (zw ZP)),
    forall (K22 : eq (getr regs 22) (zw S)),
    forall (K18 : eq (getr regs 18) (zw (Z.add I0 (x_last (J6S.InffastCtx.ffx_of s c r))))),
    forall (K16 : eq (getr regs 16) (zw (Z.add P0 (x_end (J6S.InffastCtx.ffx_of s c r))))),
    forall (K17 : eq (getr regs 17) (zw (codeptr_addr LFIX6a DFIX6a S (is_lencode s)))),
    forall (K27 : eq (getr regs 27) (zw (codeptr_addr LFIX6a DFIX6a S (is_distcode s)))),
    forall (K31 : eq (getr regs 31) (zw (-1))),
    forall (K21 : eq (getr regs 21) (zw 2)),
    forall (K23 : eq (getr regs 23) (zw 63)),
    forall (K1 : eq (getr regs 1) (zw 31)),
    forall (K8 : eq (getr regs 8) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (-1)))),
    forall (K9 : eq (getr regs 9) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) (-1)))),
    forall (HM : MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0 SV m ob),
    forall (H144 : In (pair (pair 144 8%nat) (is_wnext s)) SV),
    forall (H24 : eq (getr regs 24) (zw (Z.add WB w))),
    forall (H7 : eq (getr regs 7) (zw (Z.add WB w))),
    forall (H10 : eq (getr regs 10) (zw (Z.add P0 i))),
    forall (H19 : eq (getr regs 19) (zw (Z.add P0 i))),
    forall (H28 : eq (getr regs 28) (zw (Z.add (Z.add P0 i) 1))),
    forall (H6 : eq (getr regs 6) (zw k)),
    forall (Hk : and (Z.le 1 k) (Z.lt k (Z.pow 2 17))),
    forall (Hw : and (Z.le 0 w) (Z.lt w (arr_len (is_window s)))),
    forall (Hi : and (Z.le 0 i) (Z.lt i (arr_len (ic_outbuf c)))),
    forall (S144 : eq (rdn s6a_segs m (zw (Z.add sp 144)) 8) (Some (Z_to_le_bytes 8 (is_wnext s)))),
    forall (Hwin_m : cells s6a_segs m WB 1 1 (arr_len (is_window s)) (arr_get (is_window s))),
    forall (Hwb : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (arr_len (is_window s)))), and (Z.le 0 (arr_get (is_window s) i)) (Z.lt (arr_get (is_window s) i) 256)),
    forall (WP : forall (x : bv 64) (_ : and (Z.le P0 (bv_unsigned x)) (Z.lt (bv_unsigned x) (Z.add P0 (arr_len (ic_outbuf c))))), not (eq (m x) None)),
    forall (HdPW : sep P0 (arr_len (ic_outbuf c)) WB (arr_len (is_window s))),
    forall (HdspP : or (Z.le (Z.add sp 272) P0) (Z.le (Z.add P0 (arr_len (ic_outbuf c))) sp)),
    forall (Hv0 : Z.le 0 (arr_get (is_window s) w)),
    forall (Hv1 : Z.lt (arr_get (is_window s) w) 256),
    forall (HWB : Z.lt 0 WB),
    forall (HK' : KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) regs),
    forall (HZb : Z.le (Z.add ZP 112) (Z.pow 2 60)),
    forall (HSb : Z.le (Z.add S 7176) (Z.pow 2 60)),
    forall (HIb : Z.le (Z.add I0 (arr_len (ic_input c))) (Z.pow 2 60)),
    forall (HPb : Z.le (Z.add P0 (arr_len (ic_outbuf c))) (Z.pow 2 60)),
    forall (HWb : Z.le (Z.add WB (arr_len (is_window s))) (Z.pow 2 60)),
    forall (ShZ : shz0 s6a_segs m ZP 112),
    forall (ShS : shz0 s6a_segs m S 7176),
    forall (ShI : forall _ : Z.lt 0 (arr_len (ic_input c)), shz s6a_segs m I0 (arr_len (ic_input c))),
    forall (ShP : shz s6a_segs m P0 (arr_len (ic_outbuf c))),
    forall (ShW : shz s6a_segs m WB (arr_len (is_window s))),
    forall (ShL : shz0 s6a_segs m LFIX6a 2048),
    forall (ShD : shz0 s6a_segs m DFIX6a 128),
    forall (k1 : Z),
    forall (Hk1 : and (Z.le 0 k1) (Z.lt k1 8)),
    forall (Ha1 : addr_ok (Z.add WB w) k1),
    forall (RK1 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add WB w) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k1))),
    forall (k2 : Z),
    forall (Hk2 : and (Z.le 0 k2) (Z.lt k2 8)),
    forall (Ha2 : addr_ok (Z.add P0 i) k2),
    forall (RK2 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add P0 i) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k2))),
    forall (Kk1 : not (eq k 1)),
    forall (E1 : not (eq k1 0)),
    forall (E2 : eq k2 0),
    forall (H : and (Z.lt (Z.modulo (Z.add WB w) (Z.pow 2 3)) k1) (Z.lt (Z.land (Z.add WB w) 7) k1)),
    forall (H0 : True),
    ex (fun R : bvmap 5 (bv 64) => and (msteps s6a_segs (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word) (wbytes m (zw (Z.add P0 i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6a_rom)) (and (KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) R) (and (eq (getr R 24) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 7) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 19) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 28) (zw (Z.add (Z.add (Z.add P0 i) 1) 1))) (and (eq (getr R 6) (zw (Z.sub k 1))) (and (eq (getr R 5) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 29) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : not (eq k 1), eq (getr R 10) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : eq k 1, eq (getr R 10) (zw (is_wnext s))) (forall (q : bv 5) (_ : eq (reg_in q (cons 5%bv (cons 6%bv (cons 7%bv (cons 10%bv (cons 11%bv (cons 14%bv (cons 19%bv (cons 24%bv (cons 28%bv (cons 29%bv nil))))))))))) false), eq (getr R q) (getr regs q))))))))))))).
  Proof using HON HP0 HS0 HW0 HZP0 Hbits0 Hdistbits0 Hlenbits0 Hsp0 Hsp1 Hwnext0 Hwnext1.
    intros SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0.
    clear_layout.
    1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    let rds := lazymatch type of Kk1 with
               | _ = 1 => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)])
               | _ => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]) end in
    symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) rds
      [(24, EAdd (EVar 32%nat) (EVar 33%nat)); (7, EAdd (EVar 32%nat) (EVar 33%nat)); (10, EAdd (EVar 34%nat) (EVar 35%nat));
       (19, EAdd (EVar 34%nat) (EVar 35%nat)); (28, EAdd (EAdd (EVar 34%nat) (EVar 35%nat)) (ELit 1)); (6, EVar 36%nat);
       (2, EVar 41%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256);
       (40%nat, 2^31); (41%nat, 2^63)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w; is_wnext s; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) R HR Hfr Hms).
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  3: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  2: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  1: first [ solve [guards] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "WTRIP2A-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: repeat lazymatch goal with
         | |- getr _ ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
         end.
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; f_equal; lia]|].
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; reflexivity]|].
  all: fr_weak Hfr.
  Qed.

  (** per-case cut (                      , from                      ): one case of wtrip2aA_h as a Section lemma, its
      statement the full context and goal printed at the cut (Section names left out), so wtrip2aA_h's Qed does not re-check it *)
  Lemma wtrip2aA_c8 :
    forall (SV : list (prod (prod Z nat) Z)),
    forall (m : forall _ : bv 64, option (bv 8)),
    forall (ob : arr),
    forall (w i k : Z),
    forall (regs : bvmap 5 (bv 64)),
    forall (K2 : eq (getr regs 2) (zw sp)),
    forall (K20 : eq (getr regs 20) (zw 2147450880)),
    forall (K12 : eq (getr regs 12) (zw ZP)),
    forall (K22 : eq (getr regs 22) (zw S)),
    forall (K18 : eq (getr regs 18) (zw (Z.add I0 (x_last (J6S.InffastCtx.ffx_of s c r))))),
    forall (K16 : eq (getr regs 16) (zw (Z.add P0 (x_end (J6S.InffastCtx.ffx_of s c r))))),
    forall (K17 : eq (getr regs 17) (zw (codeptr_addr LFIX6a DFIX6a S (is_lencode s)))),
    forall (K27 : eq (getr regs 27) (zw (codeptr_addr LFIX6a DFIX6a S (is_distcode s)))),
    forall (K31 : eq (getr regs 31) (zw (-1))),
    forall (K21 : eq (getr regs 21) (zw 2)),
    forall (K23 : eq (getr regs 23) (zw 63)),
    forall (K1 : eq (getr regs 1) (zw 31)),
    forall (K8 : eq (getr regs 8) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (-1)))),
    forall (K9 : eq (getr regs 9) (zw (Z.lxor (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) (-1)))),
    forall (HM : MEMINV s6a_segs mem sp (arr_len (ic_outbuf c)) ZP S P0 SV m ob),
    forall (H144 : In (pair (pair 144 8%nat) (is_wnext s)) SV),
    forall (H24 : eq (getr regs 24) (zw (Z.add WB w))),
    forall (H7 : eq (getr regs 7) (zw (Z.add WB w))),
    forall (H10 : eq (getr regs 10) (zw (Z.add P0 i))),
    forall (H19 : eq (getr regs 19) (zw (Z.add P0 i))),
    forall (H28 : eq (getr regs 28) (zw (Z.add (Z.add P0 i) 1))),
    forall (H6 : eq (getr regs 6) (zw k)),
    forall (Hk : and (Z.le 1 k) (Z.lt k (Z.pow 2 17))),
    forall (Hw : and (Z.le 0 w) (Z.lt w (arr_len (is_window s)))),
    forall (Hi : and (Z.le 0 i) (Z.lt i (arr_len (ic_outbuf c)))),
    forall (S144 : eq (rdn s6a_segs m (zw (Z.add sp 144)) 8) (Some (Z_to_le_bytes 8 (is_wnext s)))),
    forall (Hwin_m : cells s6a_segs m WB 1 1 (arr_len (is_window s)) (arr_get (is_window s))),
    forall (Hwb : forall (i : Z) (_ : and (Z.le 0 i) (Z.lt i (arr_len (is_window s)))), and (Z.le 0 (arr_get (is_window s) i)) (Z.lt (arr_get (is_window s) i) 256)),
    forall (WP : forall (x : bv 64) (_ : and (Z.le P0 (bv_unsigned x)) (Z.lt (bv_unsigned x) (Z.add P0 (arr_len (ic_outbuf c))))), not (eq (m x) None)),
    forall (HdPW : sep P0 (arr_len (ic_outbuf c)) WB (arr_len (is_window s))),
    forall (HdspP : or (Z.le (Z.add sp 272) P0) (Z.le (Z.add P0 (arr_len (ic_outbuf c))) sp)),
    forall (Hv0 : Z.le 0 (arr_get (is_window s) w)),
    forall (Hv1 : Z.lt (arr_get (is_window s) w) 256),
    forall (HWB : Z.lt 0 WB),
    forall (HK' : KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) regs),
    forall (HZb : Z.le (Z.add ZP 112) (Z.pow 2 60)),
    forall (HSb : Z.le (Z.add S 7176) (Z.pow 2 60)),
    forall (HIb : Z.le (Z.add I0 (arr_len (ic_input c))) (Z.pow 2 60)),
    forall (HPb : Z.le (Z.add P0 (arr_len (ic_outbuf c))) (Z.pow 2 60)),
    forall (HWb : Z.le (Z.add WB (arr_len (is_window s))) (Z.pow 2 60)),
    forall (ShZ : shz0 s6a_segs m ZP 112),
    forall (ShS : shz0 s6a_segs m S 7176),
    forall (ShI : forall _ : Z.lt 0 (arr_len (ic_input c)), shz s6a_segs m I0 (arr_len (ic_input c))),
    forall (ShP : shz s6a_segs m P0 (arr_len (ic_outbuf c))),
    forall (ShW : shz s6a_segs m WB (arr_len (is_window s))),
    forall (ShL : shz0 s6a_segs m LFIX6a 2048),
    forall (ShD : shz0 s6a_segs m DFIX6a 128),
    forall (k1 : Z),
    forall (Hk1 : and (Z.le 0 k1) (Z.lt k1 8)),
    forall (Ha1 : addr_ok (Z.add WB w) k1),
    forall (RK1 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add WB w) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k1))),
    forall (k2 : Z),
    forall (Hk2 : and (Z.le 0 k2) (Z.lt k2 8)),
    forall (Ha2 : addr_ok (Z.add P0 i) k2),
    forall (RK2 : ex (fun bs : list (bv 8) => and (eq (rdn s6a_segs m (zw (Z.add (Z.div (Z.add P0 i) (Z.pow 2 3)) 2147450880)) 1) (Some bs)) (eq (bytes_le_to_Z bs) k2))),
    forall (Kk1 : not (eq k 1)),
    forall (E1 : not (eq k1 0)),
    forall (E2 : not (eq k2 0)),
    forall (H : and (Z.lt (Z.modulo (Z.add WB w) (Z.pow 2 3)) k1) (Z.lt (Z.land (Z.add WB w) 7) k1)),
    forall (H0 : and (Z.lt (Z.modulo (Z.add P0 i) (Z.pow 2 3)) k2) (Z.lt (Z.land (Z.add P0 i) 7) k2)),
    ex (fun R : bvmap 5 (bv 64) => and (msteps s6a_segs (mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) (mkst R ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word) (wbytes m (zw (Z.add P0 i)) (Z_to_le_bytes 1 (arr_get (is_window s) w))) s6a_rom)) (and (KCa sp ZP S I0 P0 (J6S.InffastCtx.ffx_of s c r) (is_lenbits s) (codeptr_addr LFIX6a DFIX6a S (is_lencode s)) (codeptr_addr LFIX6a DFIX6a S (is_distcode s)) R) (and (eq (getr R 24) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 7) (zw (Z.add (Z.add WB w) 1))) (and (eq (getr R 19) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 28) (zw (Z.add (Z.add (Z.add P0 i) 1) 1))) (and (eq (getr R 6) (zw (Z.sub k 1))) (and (eq (getr R 5) (zw (Z.add (Z.add P0 i) 1))) (and (eq (getr R 29) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : not (eq k 1), eq (getr R 10) (zw (Z.add (Z.add P0 i) 1))) (and (forall _ : eq k 1, eq (getr R 10) (zw (is_wnext s))) (forall (q : bv 5) (_ : eq (reg_in q (cons 5%bv (cons 6%bv (cons 7%bv (cons 10%bv (cons 11%bv (cons 14%bv (cons 19%bv (cons 24%bv (cons 28%bv (cons 29%bv nil))))))))))) false), eq (getr R q) (getr regs q))))))))))))).
  Proof using HON HP0 HS0 HW0 HZP0 Hbits0 Hdistbits0 Hlenbits0 Hsp0 Hsp1 Hwnext0 Hwnext1.
    intros SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0.
    clear_layout.
    1: (let d1 := kdirs E1 in let d2 := kdirs E2 in
    let d3 := lazymatch type of Kk1 with _ = 1 => constr:([false]) | _ => constr:([true]) end in
    let rds := lazymatch type of Kk1 with
               | _ = 1 => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat); RVal (EVar 40%nat)])
               | _ => constr:([RVal (EVar 37%nat); RVal (EVar 38%nat); RVal (EVar 39%nat)]) end in
    symex_open s6a_segs fastCa 40%nat ([false; false] ++ d1 ++ d2 ++ d3) rds
      [(24, EAdd (EVar 32%nat) (EVar 33%nat)); (7, EAdd (EVar 32%nat) (EVar 33%nat)); (10, EAdd (EVar 34%nat) (EVar 35%nat));
       (19, EAdd (EVar 34%nat) (EVar 35%nat)); (28, EAdd (EAdd (EVar 34%nat) (EVar 35%nat)) (ELit 1)); (6, EVar 36%nat);
       (2, EVar 41%nat); (20, ELit 2147450880); (21, ELit 2)]
      [(32%nat, 2^63); (33%nat, 2^63); (34%nat, 2^63); (35%nat, 2^32); (36%nat, 2^17); (37%nat, 8); (38%nat, 8); (39%nat, 256);
       (40%nat, 2^31); (41%nat, 2^63)] NoRegions
      [WB; w; P0; i; k; k1; k2; arr_get (is_window s) w; is_wnext s; sp] NoVals F0 F0'
      (mkst regs ((waddr! (AddrAU.f_inflate_fast + 0x768)) : word) m s6a_rom) R HR Hfr Hms).
    5: ob_sok. 4: ob_fb. 3: ob_vb. 2: ob_pins. 1: ob_sc.
  3: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  2: first [ solve [post_bnd] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  1: first [ solve [guards] | (try side); (lazymatch goal with |- exists (_ : bvmap 5 word), _ => idtac | |- _ => try post_bnd end); (guards) ].
  all: match goal with |- exists (_ : bvmap 5 word), _ => idtac | |- ?G => idtac "WTRIP2A-LEFT" G end.
  all: exists R; split; [exact Hms|]; split; [eapply KCa_frame; [ | exact HK' | exact Hfr]; reflexivity|].
  all: repeat lazymatch goal with
         | |- getr _ ?q = _ /\ _ => split; [let A := fresh "A" in symex_reg HR (q : reg) as A; rewrite A; f_equal; rewrite ?szwrap32_small by lia; lia|]
         end.
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; f_equal; lia]|].
  all: split; [intros Hc; first [exfalso; lia | symex_reg HR (10%bv : reg) as A10; rewrite A10; reflexivity]|].
  all: fr_weak Hfr.
  Qed.

(* CUT-INSERT *)
(** one byte of the copy from the window's end: +0x768 (s8 / t2 = window, a0 / s3 = out, t3 = out + 1, t1 = count),
    with its two trap checks (L127296, L127298). The last byte's walk goes on through L127630 (`ld a0,144(sp)`, wnext)
    to the cut +0xca8: the jump of L127318 lands one instruction before that cut. *)
Lemma wtrip2aA_h : forall SV m ob w i k regs,
  KC regs -> MEMIa SV m ob -> In (144, 8%nat, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_wnext X) SV ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (WB + w) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + i) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + i) ->
  OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + i + 1) -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw k ->
  1 <= k < 2 ^ 17 -> 0 <= w < WN -> 0 <= i < ON ->
  exists R, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatSim.msteps OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_segs (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst regs ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word) m OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
              (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.mkst R (if k =? 1 then ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0xca8)) : word) else ((waddr! (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.AddrAU.f_inflate_fast + 0x768)) : word))
                    (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.CatExec.wbytes m (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + i)) (Z_to_le_bytes 1 (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.ZIface.arr_get (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateState.is_window s) w))) OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.D17b.DUAU.Tr2.D6A.Segs6a.s6a_rom)
   /\ KC R /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 24 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (WB + w + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 7 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (WB + w + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 19 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + i + 1)
   /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 28 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + i + 1 + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 6 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (k - 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 5 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + i + 1) /\ OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 29 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + i + 1)
   /\ (k <> 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (P0 + i + 1)) /\ (k = 1 -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R 10 = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Expr.zw (OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.ZlibSpec.zmodel.InflateFast.x_wnext X))
   /\ (forall q, OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.E1.SymEx2Tac.reg_in q [5; 6; 7; 10; 11; 14; 19; 24; 28; 29]%bv = false -> OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr R q = OSSVerify.Proofs.zlib.api_driver.lib.asan_ubsan_agrees.PropExec.getr regs q).
Proof using A HON HP0 HS0 HW0 HWpos HZP0 Hbits0 Hd_spP Hdistbits0 Hlenbits0 Hsp0 Hsp1 Hwnext0 Hwnext1.
  intros SV m ob w i k regs HK HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi.
  pose proof (fcells_get s6a_segs sp m SV _ _ _ (MEMI_saved SV m ob HM) H144) as S144. unfold cell in S144.
  pose proof (MEMI_win C SV m ob HM) as Hwin_m. pose proof (ifp_win_b C) as Hwb.
  pose proof (MEMI_map_P SV m ob HM) as WP. pose proof (ifp_d_PW C) as HdPW.
  pose proof Hd_spP as HdspP. unfold sep in HdspP.
  destruct (Hwb w ltac:(lia)) as [Hv0 Hv1]. assert (HWB : 0 < WB) by (apply HWpos; lia).
  cbn [x_wnext ffx_of] in *.
  pose proof HK as HK'. kca_destr HK. unfold SHB in K20.
  pose proof (sh_bounds A) as (HZb & HSb & HIb & HPb & HWb).
  shf SV m ob HM. specialize (ShP ltac:(lia)). specialize (ShW ltac:(lia)).
  destruct (sh_byte s6a_segs m WB WN (WB + w) ShW ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k1 & Hk1 & Ha1 & RK1).
  destruct (sh_byte s6a_segs m P0 ON (P0 + i) ShP ltac:(lia) ltac:(lia) ltac:(lia) ltac:(lia)) as (k2 & Hk2 & Ha2 & RK2).
  destruct (Z.eqb_spec k 1) as [Kk1|Kk1];
  destruct (Z.eqb_spec k1 0) as [E1|E1]; destruct (Z.eqb_spec k2 0) as [E2|E2];
    slow1 (WB + w) k1 E1 Ha1; slow1 (P0 + i) k2 E2 Ha2.
    - (* CUT1-BEGIN *)
    exact (wtrip2aA_c1 SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0).
      (* CUT1-END *)
    - (* CUT2-BEGIN *)
    exact (wtrip2aA_c2 SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0).
      (* CUT2-END *)
    - (* CUT3-BEGIN *)
    exact (wtrip2aA_c3 SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0).
      (* CUT3-END *)
    - (* CUT4-BEGIN *)
    exact (wtrip2aA_c4 SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0).
      (* CUT4-END *)
    - (* CUT5-BEGIN *)
    exact (wtrip2aA_c5 SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0).
      (* CUT5-END *)
    - (* CUT6-BEGIN *)
    exact (wtrip2aA_c6 SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0).
      (* CUT6-END *)
    - (* CUT7-BEGIN *)
    exact (wtrip2aA_c7 SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0).
      (* CUT7-END *)
    - (* CUT8-BEGIN *)
    exact (wtrip2aA_c8 SV m ob w i k regs K2 K20 K12 K22 K18 K16 K17 K27 K31 K21 K23 K1 K8 K9 HM H144 H24 H7 H10 H19 H28 H6 Hk Hw Hi S144 Hwin_m Hwb WP HdPW HdspP Hv0 Hv1 HWB HK' HZb HSb HIb HPb HWb ShZ ShS ShI ShP ShW ShL ShD k1 Hk1 Ha1 RK1 k2 Hk2 Ha2 RK2 Kk1 E1 E2 H H0).
      (* CUT8-END *)
Qed.

End Walk.
End FXG.
Ltac Zify.zify_convert_to_euclidean_division_equations_flag ::= constr:(true).
